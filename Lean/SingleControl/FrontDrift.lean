module
public import SingleControl.InletTail
public import Boundary.ThinVelocity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Error accounting for a passage with vorticity feedback -/
@[expose] public noncomputable section
namespace SingleControl.Reversal
open Set Metric Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Cone.Transition
open scoped ContDiff Topology

variable {K Ω Γ : Set Plane} {m F : Plane → ℝ} {Y : Extension.Flow K m}
    {D : Drift Ω} {e : ℝ → ℝ} {z : ℝ → Scalar Ω} {σ b : ℝ}
local notation "μ" => volume.restrict Ω
local notation "τ" => volume.restrict (Icc (0:ℝ) 1)

def coupled (dom : Domain Ω Γ) (Y : Extension.Flow K m) (σ : ℝ) (z : ℝ → Scalar Ω)
    (t : ℝ) (y : Plane) := base Y σ t y + σ • curlVelocity dom (z t) y

theorem relax {V Z : ℝ → Plane → Vec}
    (hn : NearDrift D V e 1 1) (hb : 0 ≤ b)
    (hz : ∀ t ∈ Icc (0:ℝ) 1, ∀ᵐ x ∂μ, ‖V t x - Z t x‖ ≤ b) :
    NearDrift D Z (fun t => e t + b) 1 1 := by
  refine ⟨hn.1.add (memLp_const _),?_⟩
  filter_upwards [hn.2,ae_restrict_mem measurableSet_Icc] with t ht h
  obtain ⟨he,U,hU,hm⟩ := ht
  refine ⟨add_nonneg he hb,U,hU,?_⟩
  filter_upwards [hm,hz t h] with x hx hx'
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add hx hx').trans_eq (by ring))

theorem accumulated_add (he : MemLp e 2 τ) (hb : 0 ≤ b) {s : ℝ}
    (hs : s ∈ Icc (0:ℝ) 1) :
    accumulated (fun t => e t + b) s ≤ accumulated e s + b := by
  have hi : IntervalIntegrable e volume 0 s :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr
      (IntegrableOn.mono_set (he.integrable (by norm_num)) (Icc_subset_Icc_right hs.2))
  unfold accumulated
  rw [intervalIntegral.integral_add hi intervalIntegrable_const,
    intervalIntegral.integral_const,sub_zero,smul_eq_mul]
  exact add_le_add le_rfl (mul_le_of_le_one_left hb hs.2)

theorem max_incoming (dom : Domain Ω Γ) (hf : Continuous F) :
    ∃ M : ℝ, 0 ≤ M ∧ (∀ s ∈ Icc (0:ℝ) 1, ∀ x ∈ frontier Ω, |incoming F s x| ≤ M) ∧
      ∀ (κ : ℝ) (D : Drift Ω) (z : ℝ → Scalar Ω) (W : ℝ → H Ω),
        0 < κ → WallPath κ 1 D z W (incoming F) → z 0 = 0 →
        ∀ s ∈ Icc (0:ℝ) 1, ∀ᵐ x ∂μ, |z s x| ≤ M := by
  obtain ⟨M,hM,hm,_⟩ := both_bounds dom (continuous_const (y := (0:ℝ)))
    (contDiff_const (c := (0:ℝ))) hf
  refine ⟨M,hM,hm,?_⟩
  intro κ D z W hκ hw h₀ s hs
  refine hw.bound_abs dom hκ.le ?_ ((ae_restrict_mem measurableSet_Icc).mono hm) hs
  rw [h₀]
  filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict Ω)] with x hx
  rw [hx]
  simpa using hM

end SingleControl.Reversal
