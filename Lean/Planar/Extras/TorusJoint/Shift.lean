module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.ForceShift
public import Mathlib.Tactic.Linarith

/-!
# Uniform control of translated forces

A single continuous approximation controls the translation modulus.
The other two errors are integrated on subintervals of the doubled horizon.
-/

@[expose] public noncomputable section
namespace Planar.Extras.TorusJoint

open Set Filter MeasureTheory
open scoped Topology

/-- Each of the two outer legs of a comparison is a difference of
approximants at the same starting time. Only the middle leg needs the
uniform continuity of one fixed approximant. -/
private theorem three_legs {X : Type*} [NormedAddCommGroup X] (x y z w : X) :
    ‖x - w‖ ^ 2 ≤ 3 * (‖x - y‖ ^ 2 + ‖y - z‖ ^ 2 + ‖z - w‖ ^ 2) := by
  have h := dist_triangle4 x y z w
  simp only [dist_eq_norm] at h
  have hs := pow_le_pow_left₀ (norm_nonneg _) h 2
  nlinarith only [hs, sq_nonneg (‖x-y‖ - ‖y-z‖), sq_nonneg (‖x-y‖ - ‖z-w‖),
    sq_nonneg (‖y-z‖ - ‖z-w‖)]

/-- Uniform control over all nearby starts and every pair of sufficiently
late indices, without any common pointwise bound on the approximants. -/
theorem shift_control_of_uniform_tail {X : Type*} [NormedAddCommGroup X] {T : ℝ}
    {g : ℕ → ℝ → X} (hT : 0 < T) (hg : ∀ n, Continuous (g n))
    (hc : ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ n ≥ N, ∀ k ≥ N, ∀ a ∈ Icc 0 T,
      (∫ t in Icc 0 T, ‖g n (a+t) - g k (a+t)‖ ^ 2) < η)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N, ∀ k ≥ N, ∀ a ∈ Icc 0 T, ∀ b ∈ Icc 0 T,
      dist a b < δ → (∫ t in Icc 0 T, ‖g n (a+t) - g k (b+t)‖ ^ 2) < ε := by
  have hη := div_pos hε (by norm_num : (0:ℝ) < 9)
  obtain ⟨N, hN⟩ := hc _ hη
  have hu := (isCompact_Icc (a := 0) (b := T+T)).uniformContinuousOn_of_continuous
    (hg N).continuousOn
  have hr := div_pos hη hT
  obtain ⟨δ, hδ, hu'⟩ := Metric.uniformContinuousOn_iff.mp hu _ (Real.sqrt_pos.mpr hr)
  refine ⟨δ, hδ, N, ?_⟩
  intro n hn k hk a ha b hb hab
  let D (i j : ℕ) (u v t : ℝ) := ‖g i (u+t) - g j (v+t)‖ ^ 2
  have hi (i j : ℕ) (u v : ℝ) : IntegrableOn (D i j u v) (Icc 0 T) := by
    have hcont (l : ℕ) (s : ℝ) : Continuous (fun t => g l (s+t)) :=
      (hg l).comp (continuous_const.add continuous_id)
    exact (((hcont i u).sub (hcont j v)).norm.pow 2).integrableOn_Icc
  have hmid : (∫ t in Icc 0 T, D N N a b t) ≤ ε / 9 := by
    calc
      _ ≤ ∫ _ in Icc 0 T, (ε / 9) / T := by
        refine setIntegral_mono_on (hi N N a b) continuous_const.integrableOn_Icc
          measurableSet_Icc ?_
        intro t ht
        have hsum {s : ℝ} (hs : s ∈ Icc 0 T) : s + t ∈ Icc 0 (T+T) :=
          ⟨add_nonneg hs.1 ht.1, add_le_add hs.2 ht.2⟩
        have h := hu' _ (hsum ha) _ (hsum hb) (by rwa [dist_add_right])
        rw [dist_eq_norm] at h
        have h' := pow_le_pow_left₀ (norm_nonneg _) h.le 2
        rw [Real.sq_sqrt hr.le] at h'
        exact h'
      _ = _ := by
        rw [setIntegral_const, Real.volume_real_Icc_of_le hT.le, sub_zero, smul_eq_mul,
          mul_div_cancel₀ _ hT.ne']
  have hleft : (∫ t in Icc 0 T, D n N a a t) < ε / 9 := hN n hn N le_rfl a ha
  have hright : (∫ t in Icc 0 T, D N k b b t) < ε / 9 := hN N le_rfl k hk b hb
  calc
    _ ≤ ∫ t in Icc 0 T, 3 * (D n N a a t + D N N a b t + D N k b b t) := by
      refine integral_mono (hi n k a b)
        ((((hi n N a a).add (hi N N a b)).add (hi N k b b)).const_mul _) ?_
      intro t
      exact three_legs (g n (a+t)) (g N (a+t)) (g N (b+t)) (g k (b+t))
    _ < ε := by
      rw [integral_const_mul, integral_add (f := fun t => D n N a a t + D N N a b t)
        ((hi n N a a).add (hi N N a b)) (hi N k b b),
        integral_add (hi n N a a) (hi N N a b)]
      linarith only [hleft, hmid, hright]

open FlowAnalysis RealSmoothSobolev PhysicalForcedReference ControlFoundations
open ControlFoundations.ForcedEvolution (ForceCauchy)
open CanonicalLinearizedProjection (Family)

attribute [local irreducible] TorusSobolev.HasOrder

/-- An order-`m-1` Cauchy family on the doubled time interval has one
tail modulus for all nearby starting times in the original interval. -/
theorem shift_control {m : ℕ} {T : ℝ} {F : ℕ → Family}
    (hT : 0 < T) (hc : ForceCauchy m (T+T) F) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N, ∀ k ≥ N, ∀ a ∈ Icc 0 T, ∀ b ∈ Icc 0 T,
      dist a b < δ → (∫ t in Icc 0 T, ‖realize (m-1) (field (ForceCost.shift a (F n)) t) -
        realize (m-1) (field (ForceCost.shift b (F k)) t)‖ ^ 2) < ε := by
  let g (n : ℕ) (t : ℝ) := realize (m-1) (field (F n) t)
  have hg (n : ℕ) : Continuous (g n) := (field_contDiff (F n) (m-1)).continuous
  refine shift_control_of_uniform_tail hT hg ?_ hε
  intro η hη
  obtain ⟨N,hN⟩ := hc η hη
  refine ⟨N, fun n hn k hk a ha => ?_⟩
  have hi : IntegrableOn (fun t => ‖g n t - g k t‖ ^ 2) (Icc 0 (T+T)) :=
    (((hg n).sub (hg k)).norm.pow 2).integrableOn_Icc
  exact (ForceCost.shift_le hi (fun _ => sq_nonneg _) ha.1 hT.le
    (add_le_add_left ha.2 T)).trans_lt (hN n hn k hk)

end Planar.Extras.TorusJoint
