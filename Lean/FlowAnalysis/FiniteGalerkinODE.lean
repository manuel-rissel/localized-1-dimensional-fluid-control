module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.MathlibImports

@[expose] public section

/-!
# Construction of forced variational Galerkin trajectories

The vector field is the Riesz representative of the diffusion, transport and
forcing functionals. Picard--Lindelöf is applied on a unit ball at each restart.
A finite time grid then produces a solution on the entire requested interval.
An integrating factor supplies the uniform radius for arbitrary continuous
forcing, including force in the kernel of the diffusion.

This module is an independent implementation of these standard arguments.
The two-sided derivative gluing argument follows the Apache-2.0 source
`uda-lab/leray-hopf`, commit `e704400f2fb2f26b2ee7f4372c3e1ecbbc82f3dc`,
`LerayHopf/Galerkin/DissipativeODE.lean`, adapted to within-interval derivatives
and time-dependent forcing. See `third_party/uda_leray_hopf/LICENSE`.
-/

noncomputable section

namespace FlowAnalysis.FiniteGalerkinODE

open Set Metric MeasureTheory Filter
open scoped Topology NNReal InnerProductSpace

structure VariationalGalerkinSystem
    (W : Type*) [NormedAddCommGroup W] [InnerProductSpace ℝ W] where
  diffusion : W →L[ℝ] W →L[ℝ] ℝ
  convection : W →L[ℝ] W →L[ℝ] W →L[ℝ] ℝ
  convectionBound : ℝ
  convectionBound_nonneg : 0 ≤ convectionBound
  convection_norm_le : ∀ u v, ‖convection u v‖ ≤ convectionBound * ‖u‖ * ‖v‖
  diffusion_nonneg : ∀ u, 0 ≤ diffusion u u
  convection_skew : ∀ u v w, convection u v w = -convection u w v

structure VariationalGalerkinProblem
    (W : Type*) [NormedAddCommGroup W] [InnerProductSpace ℝ W] where
  system : VariationalGalerkinSystem W
  forcing : ℝ → W →L[ℝ] ℝ
  initial : W

namespace VariationalGalerkinProblem

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]

def rhs (P : VariationalGalerkinProblem W) (t : ℝ) (z : W) : W :=
  (InnerProductSpace.toDual ℝ W).symm
    (P.forcing t - P.system.diffusion z - P.system.convection z z)

theorem inner_rhs (P : VariationalGalerkinProblem W) (t : ℝ) (z w : W) :
    ⟪P.rhs t z, w⟫_ℝ =
      -P.system.diffusion z w - P.system.convection z z w + P.forcing t w := by
  rw [rhs, InnerProductSpace.toDual_symm_apply]
  simp only [sub_apply]
  ring

def withInitial (P : VariationalGalerkinProblem W) (z : W) : VariationalGalerkinProblem W :=
  { P with initial := z }

@[simp] theorem withInitial_rhs (P : VariationalGalerkinProblem W) (z : W) :
    (P.withInitial z).rhs = P.rhs := rfl

structure LocalSolutionOn (P : VariationalGalerkinProblem W)
    {a b : ℝ} (t₀ : Icc a b) where
  toFun : ℝ → W
  initial : toFun t₀ = P.initial
  hasDerivWithinAt : ∀ t ∈ Icc a b,
    HasDerivWithinAt toFun (P.rhs t (toFun t)) (Icc a b) t

theorem LocalSolutionOn.continuousOn {P : VariationalGalerkinProblem W}
    {a b : ℝ} {t₀ : Icc a b} (u : P.LocalSolutionOn t₀) :
    ContinuousOn u.toFun (Icc a b) :=
  fun t ht => (u.hasDerivWithinAt t ht).continuousWithinAt

theorem rhs_norm_le (P : VariationalGalerkinProblem W) (t : ℝ) (z : W) :
    ‖P.rhs t z‖ ≤ ‖P.forcing t‖ + ‖P.system.diffusion‖ * ‖z‖ +
      P.system.convectionBound * ‖z‖ ^ 2 := by
  rw [rhs, LinearIsometryEquiv.norm_map]
  calc
    ‖P.forcing t - P.system.diffusion z - P.system.convection z z‖
      ≤ ‖P.forcing t‖ + ‖P.system.diffusion z‖ + ‖P.system.convection z z‖ :=
        (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ ‖P.forcing t‖ + ‖P.system.diffusion‖ * ‖z‖ +
        P.system.convectionBound * ‖z‖ ^ 2 := by
      nlinarith [P.system.diffusion.le_opNorm z, P.system.convection_norm_le z z]

private theorem rhs_difference_bound (P : VariationalGalerkinProblem W)
    (t R : ℝ) {z w : W} (hz : ‖z‖ ≤ R) (hw : ‖w‖ ≤ R) :
    ‖P.rhs t z - P.rhs t w‖ ≤
      (‖P.system.diffusion‖ + 2 * P.system.convectionBound * R) * ‖z - w‖ := by
  have hform : (P.forcing t - P.system.diffusion z - P.system.convection z z) -
      (P.forcing t - P.system.diffusion w - P.system.convection w w) =
      -P.system.diffusion (z - w) -
        (P.system.convection z (z - w) + P.system.convection (z - w) w) := by
    ext v
    simp only [sub_apply, neg_apply,
      add_apply, map_sub]
    ring
  rw [rhs, rhs, ← map_sub, LinearIsometryEquiv.norm_map, hform]
  have htri := (norm_sub_le (-P.system.diffusion (z - w))
    (P.system.convection z (z - w) + P.system.convection (z - w) w)).trans
      (add_le_add le_rfl (norm_add_le _ _))
  rw [norm_neg] at htri
  have h1 := P.system.convection_norm_le z (z - w)
  have h2 := P.system.convection_norm_le (z - w) w
  have h3 := P.system.diffusion.le_opNorm (z - w)
  have hz' := mul_le_mul_of_nonneg_right hz
    (mul_nonneg P.system.convectionBound_nonneg (norm_nonneg (z - w)))
  have hw' := mul_le_mul_of_nonneg_right hw
    (mul_nonneg P.system.convectionBound_nonneg (norm_nonneg (z - w)))
  nlinarith

private theorem restart (P : VariationalGalerkinProblem W) {a b M R : ℝ}
    (hab : a ≤ b) (hR : 0 ≤ R) (hM : 0 ≤ M)
    (hF : Continuous P.forcing) (hMbound : ∀ t ∈ Icc a b, ‖P.forcing t‖ ≤ M)
    {x : W} (hx : ‖x‖ ≤ R)
    (hstep : (M + ‖P.system.diffusion‖ * (R + 1) +
      P.system.convectionBound * (R + 1) ^ 2) * (b - a) ≤ 1) :
    Nonempty ((P.withInitial x).LocalSolutionOn (⟨a, le_rfl, hab⟩ : Icc a b)) := by
  let C : ℝ≥0 := NNReal.mk (M + ‖P.system.diffusion‖ * (R + 1) +
    P.system.convectionBound * (R + 1) ^ 2) (by
      have := P.system.convectionBound_nonneg; positivity)
  let K : ℝ≥0 := NNReal.mk (‖P.system.diffusion‖ + 2 * P.system.convectionBound * (R + 1)) (by
    have := P.system.convectionBound_nonneg; positivity)
  have hn (z : W) (hz : z ∈ closedBall x (1 : ℝ)) : ‖z‖ ≤ R + 1 := by
    have hz' : ‖z - x‖ ≤ 1 := by simpa only [mem_closedBall, dist_eq_norm] using hz
    have := norm_add_le (z - x) x
    simpa only [sub_add_cancel] using (this.trans (by linarith : ‖z - x‖ + ‖x‖ ≤ R + 1))
  have hPL : IsPicardLindelof P.rhs (⟨a, le_rfl, hab⟩ : Icc a b) x 1 0 C K := by
    constructor
    · intro t _
      apply LipschitzOnWith.of_dist_le_mul
      intro z hz w hw
      simpa only [K, NNReal.coe_mk, dist_eq_norm] using
        P.rhs_difference_bound t (R + 1) (hn z hz) (hn w hw)
    · intro z _
      have hc : Continuous (fun t => P.rhs t z) := by unfold rhs; fun_prop
      exact hc.continuousOn
    · intro t ht z hz
      have hzn := hn z hz
      have hs : ‖z‖ ^ 2 ≤ (R + 1) ^ 2 := (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 hzn
      exact (P.rhs_norm_le t z).trans (by
        change _ ≤ M + ‖P.system.diffusion‖ * (R + 1) + P.system.convectionBound * (R + 1) ^ 2
        exact add_le_add
          (add_le_add (hMbound t ht) (mul_le_mul_of_nonneg_left hzn P.system.diffusion.opNorm_nonneg))
          (mul_le_mul_of_nonneg_left hs P.system.convectionBound_nonneg))
    · simpa only [C, NNReal.coe_mk, NNReal.coe_one, NNReal.coe_zero, sub_zero, sub_self,
        max_eq_left (sub_nonneg.mpr hab)] using hstep
  obtain ⟨u, hu, hd⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  exact ⟨⟨u, hu, hd⟩⟩

/-- Join two solutions at their common value; the one-sided derivatives agree
because both derivatives equal the same time-dependent vector field. -/
theorem LocalSolutionOn.concat {P : VariationalGalerkinProblem W} {a b c : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c)
    (u : P.LocalSolutionOn (⟨a, le_rfl, hab⟩ : Icc a b))
    (v : (P.withInitial (u.toFun b)).LocalSolutionOn (⟨b, le_rfl, hbc⟩ : Icc b c)) :
    Nonempty (P.LocalSolutionOn (⟨a, le_rfl, hab.trans hbc⟩ : Icc a c)) := by
  let w : ℝ → W := fun t => if t ≤ b then u.toFun t else v.toFun t
  have hvb : v.toFun b = u.toFun b := v.initial
  have hwleft : EqOn w u.toFun (Icc a b) := fun t ht => by simp only [w, ite_eq_left ht.2]
  have hwright : EqOn w v.toFun (Icc b c) := by
    intro t ht
    by_cases h : t ≤ b
    · have he : t = b := le_antisymm h ht.1
      subst t
      simp only [w, ite_eq_left le_rfl, hvb]
    · simp only [w, ite_eq_right h]
  refine ⟨⟨w, (hwleft ⟨le_rfl, hab⟩).trans u.initial, ?_⟩⟩
  intro t ht
  by_cases htb : t = b
  · subst t
    have hl := (u.hasDerivWithinAt b ⟨hab, le_rfl⟩).congr_of_mem hwleft ⟨hab, le_rfl⟩
    have hr := (v.hasDerivWithinAt b ⟨le_rfl, hbc⟩).congr_of_mem hwright ⟨le_rfl, hbc⟩
    have hu : w b = u.toFun b := hwleft ⟨hab, le_rfl⟩
    have hv : w b = v.toFun b := hwright ⟨le_rfl, hbc⟩
    rw [withInitial_rhs, ← hv] at hr
    rw [← hu] at hl
    simpa only [Icc_union_Icc_eq_Icc hab hbc] using hl.union hr
  · rcases lt_or_gt_of_ne htb with hlt | hgt
    · have he : Icc a b =ᶠ[𝓝 t] Icc a c := by
        filter_upwards [Iio_mem_nhds hlt] with s hs
        apply propext
        exact ⟨fun h => ⟨h.1, h.2.trans hbc⟩, fun h => ⟨h.1, hs.le⟩⟩
      have hf : w =ᶠ[𝓝 t] u.toFun := by
        filter_upwards [Iio_mem_nhds hlt] with s hs
        simp only [w, ite_eq_left (mem_Iio.mp hs).le]
      have hd := (u.hasDerivWithinAt t ⟨ht.1, hlt.le⟩).congr_set he
      simpa only [w, ite_eq_left hlt.le] using
        hd.congr_of_eventuallyEq (hf.filter_mono inf_le_left) (hf.self_of_nhds)
    · have he : Icc b c =ᶠ[𝓝 t] Icc a c := by
        filter_upwards [Ioi_mem_nhds hgt] with s hs
        apply propext
        exact ⟨fun h => ⟨hab.trans h.1, h.2⟩, fun h => ⟨hs.le, h.2⟩⟩
      have hf : w =ᶠ[𝓝 t] v.toFun := by
        filter_upwards [Ioi_mem_nhds hgt] with s hs
        simp only [w, ite_eq_right (not_le.mpr (mem_Ioi.mp hs))]
      have hd := (v.hasDerivWithinAt t ⟨hgt.le, ht.2⟩).congr_set he
      simpa only [withInitial_rhs, w, ite_eq_right (not_le.mpr hgt)] using
        hd.congr_of_eventuallyEq (hf.filter_mono inf_le_left) (hf.self_of_nhds)

/-- A common bound for all prefix solutions supplies enough Picard restarts
to reach the prescribed final time. -/
theorem exists_solutionOn_of_apriori_bound (P : VariationalGalerkinProblem W)
    {a b : ℝ} (hab : a ≤ b) (hF : Continuous P.forcing)
    (M R : ℝ) (hM : 0 ≤ M) (hR : 0 ≤ R)
    (hMbound : ∀ t ∈ Icc a b, ‖P.forcing t‖ ≤ M)
    (hbound : ∀ (s : ℝ) (has : a ≤ s), s ≤ b →
      ∀ u : P.LocalSolutionOn (⟨a, le_rfl, has⟩ : Icc a s), ‖u.toFun s‖ ≤ R) :
    Nonempty (P.LocalSolutionOn (⟨a, le_rfl, hab⟩ : Icc a b)) := by
  let C := M + ‖P.system.diffusion‖ * (R + 1) + P.system.convectionBound * (R + 1) ^ 2
  have hC : 0 ≤ C := by dsimp [C]; have := P.system.convectionBound_nonneg; positivity
  let δ := 1 / (C + 1)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hCδ : C * δ ≤ 1 := by
    change C * (1 / (C + 1)) ≤ 1
    rw [mul_one_div]
    exact (div_le_one (by linarith)).2 (by linarith)
  let τ : ℕ → ℝ := fun n => min (a + n * δ) b
  have hτa (n : ℕ) : a ≤ τ n := by
    apply le_min _ hab
    have : 0 ≤ (n : ℝ) * δ := mul_nonneg (Nat.cast_nonneg _) hδ.le
    linarith
  have hτb (n : ℕ) : τ n ≤ b := min_le_right _ _
  have hτ0 : τ 0 = a := by simp only [τ, Nat.cast_zero, zero_mul, add_zero, min_eq_left hab]
  have hτmono (n : ℕ) : τ n ≤ τ (n + 1) := by
    apply min_le_min_right
    push_cast
    have := hδ.le
    nlinarith
  have hτstep (n : ℕ) : τ (n + 1) - τ n ≤ δ := by
    by_cases hn : a + (n : ℝ) * δ ≤ b
    · have hnext : τ (n + 1) ≤ a + ((n + 1 : ℕ) : ℝ) * δ := min_le_left _ _
      have hnow : τ n = a + (n : ℝ) * δ := min_eq_left hn
      rw [hnow]
      push_cast at hnext
      nlinarith
    · have hnow : τ n = b := min_eq_right (le_of_not_ge hn)
      rw [hnow]
      have := hτb (n + 1)
      linarith
  have hsolve : ∀ n, Nonempty (P.LocalSolutionOn (⟨a, le_rfl, hτa n⟩ : Icc a (τ n))) := by
    intro n
    induction n with
    | zero =>
      obtain ⟨u⟩ := P.restart (M := M) (R := ‖P.initial‖)
        (hτa 0) (norm_nonneg _) hM hF
        (fun t ht => hMbound t ⟨ht.1, ht.2.trans (hτb 0)⟩) le_rfl (by simp [hτ0])
      exact ⟨⟨u.toFun, u.initial, u.hasDerivWithinAt⟩⟩
    | succ n ih =>
      obtain ⟨u⟩ := ih
      have hu : ‖u.toFun (τ n)‖ ≤ R := hbound (τ n) (hτa n) (hτb n) u
      have hsmall : C * (τ (n + 1) - τ n) ≤ 1 :=
        (mul_le_mul_of_nonneg_left (hτstep n) hC).trans hCδ
      obtain ⟨v⟩ := P.restart (hτmono n) hR hM hF
        (fun t ht => hMbound t ⟨(hτa n).trans ht.1, ht.2.trans (hτb (n + 1))⟩) hu hsmall
      exact u.concat (hτa n) (hτmono n) v
  obtain ⟨N, hN⟩ := exists_nat_ge ((b - a) / δ)
  have hN' : b ≤ a + (N : ℝ) * δ := by
    have := (div_le_iff₀ hδ).mp hN
    linarith
  have hlast : τ N = b := min_eq_right hN'
  obtain ⟨u⟩ := hsolve N
  have hsub : Icc a b ⊆ Icc a (τ N) := fun t ht => ⟨ht.1, ht.2.trans hlast.symm.le⟩
  exact ⟨⟨u.toFun, u.initial, fun t ht => (u.hasDerivWithinAt t (hsub ht)).mono hsub⟩⟩

/-- The energy derivative follows from the actual ODE and the skew transport form. -/
theorem LocalSolutionOn.energy_hasDerivWithinAt {P : VariationalGalerkinProblem W}
    {a b : ℝ} {t₀ : Icc a b} (u : P.LocalSolutionOn t₀) {t : ℝ} (ht : t ∈ Icc a b) :
    HasDerivWithinAt (fun s => ‖u.toFun s‖ ^ 2)
      (-2 * P.system.diffusion (u.toFun t) (u.toFun t) + 2 * P.forcing t (u.toFun t))
      (Icc a b) t := by
  have hc : P.system.convection (u.toFun t) (u.toFun t) (u.toFun t) = 0 := by
    linarith [P.system.convection_skew (u.toFun t) (u.toFun t) (u.toFun t)]
  convert (u.hasDerivWithinAt t ht).norm_sq using 1
  rw [real_inner_comm, P.inner_rhs, hc]
  ring

/-- A forcing bound controls the energy even when diffusion has a nontrivial kernel. -/
theorem LocalSolutionOn.norm_sq_le_forcing_bound {P : VariationalGalerkinProblem W}
    {a b : ℝ} (hab : a ≤ b)
    (u : P.LocalSolutionOn (⟨a, le_rfl, hab⟩ : Icc a b)) (M : ℝ)
    (hMbound : ∀ t ∈ Icc a b, ‖P.forcing t‖ ≤ M) :
    ∀ t ∈ Icc a b, ‖u.toFun t‖ ^ 2 ≤
      (‖P.initial‖ ^ 2 + M ^ 2) * Real.exp (t - a) := by
  let Z : ℝ → ℝ := fun t => Real.exp (a - t) * (‖u.toFun t‖ ^ 2 + M ^ 2)
  let Z' : ℝ → ℝ := fun t => Real.exp (a - t) *
    (-2 * P.system.diffusion (u.toFun t) (u.toFun t) +
      2 * P.forcing t (u.toFun t) - (‖u.toFun t‖ ^ 2 + M ^ 2))
  have hd (t : ℝ) (ht : t ∈ Icc a b) : HasDerivWithinAt Z (Z' t) (Icc a b) t := by
    have he := ((hasDerivAt_const t a).fun_sub (hasDerivAt_id t)).exp
    have hu := (u.energy_hasDerivWithinAt ht).add_const (M ^ 2)
    convert he.hasDerivWithinAt.fun_mul hu using 1 <;> dsimp [Z, Z']
    ring
  have hnon (t : ℝ) (ht : t ∈ Icc a b) : Z' t ≤ 0 := by
    apply mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
    have hf : P.forcing t (u.toFun t) ≤ M * ‖u.toFun t‖ := by
      calc
        P.forcing t (u.toFun t) ≤ ‖P.forcing t (u.toFun t)‖ := le_abs_self _
        _ ≤ ‖P.forcing t‖ * ‖u.toFun t‖ := (P.forcing t).le_opNorm _
        _ ≤ M * ‖u.toFun t‖ := mul_le_mul_of_nonneg_right (hMbound t ht) (norm_nonneg _)
    nlinarith [P.system.diffusion_nonneg (u.toFun t), sq_nonneg (M - ‖u.toFun t‖)]
  have hanti : AntitoneOn Z (Icc a b) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b)
      (fun t ht => (hd t ht).continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).mono interior_subset)
      (fun t ht => hnon t (interior_subset ht))
  intro t ht
  have hz := hanti ⟨le_rfl, hab⟩ ht ht.1
  change Real.exp (a - t) * (‖u.toFun t‖ ^ 2 + M ^ 2) ≤
    Real.exp (a - a) * (‖u.toFun a‖ ^ 2 + M ^ 2) at hz
  rw [sub_self, Real.exp_zero, one_mul, u.initial] at hz
  have hinv : Real.exp (t - a) * Real.exp (a - t) = 1 := by
    rw [← Real.exp_add, show (t - a) + (a - t) = 0 by ring, Real.exp_zero]
  have hmul := mul_le_mul_of_nonneg_left hz (Real.exp_pos (t - a)).le
  rw [← mul_assoc, hinv, one_mul] at hmul
  nlinarith [sq_nonneg M]

/-- Continuous bounded forcing gives a solution on every prescribed finite interval. -/
theorem exists_solutionOn_of_forcing_bound (P : VariationalGalerkinProblem W)
    {a b : ℝ} (hab : a ≤ b) (hF : Continuous P.forcing)
    (M : ℝ) (hM : 0 ≤ M) (hMbound : ∀ t ∈ Icc a b, ‖P.forcing t‖ ≤ M) :
    Nonempty (P.LocalSolutionOn (⟨a, le_rfl, hab⟩ : Icc a b)) := by
  let B := (‖P.initial‖ ^ 2 + M ^ 2) * Real.exp (b - a)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  apply P.exists_solutionOn_of_apriori_bound hab hF M (Real.sqrt B) hM
    (Real.sqrt_nonneg _) hMbound
  intro s has hsb u
  apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg B)).mp
  rw [Real.sq_sqrt hB]
  have hlocal := u.norm_sq_le_forcing_bound has M
    (fun t ht => hMbound t ⟨ht.1, ht.2.trans hsb⟩) s ⟨has, le_rfl⟩
  exact hlocal.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (sub_le_sub_right hsb a)) (by positivity))

/-- The compact time interval supplies its own forcing bound; no energy estimate
or existence assertion is an input to this theorem. -/
theorem exists_solutionOn (P : VariationalGalerkinProblem W)
    {a b : ℝ} (hab : a ≤ b) (hF : Continuous P.forcing) :
    Nonempty (P.LocalSolutionOn (⟨a, le_rfl, hab⟩ : Icc a b)) := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.image hF.norm).bddAbove
  apply P.exists_solutionOn_of_forcing_bound hab hF (max M 0) (le_max_right _ _)
  intro t ht
  exact (hM (mem_image_of_mem _ ht)).trans (le_max_left _ _)

/-- The finite trajectory satisfies the exact integrated energy identity. -/
theorem LocalSolutionOn.energyIdentity {P : VariationalGalerkinProblem W}
    {a b : ℝ} (hab : a ≤ b)
    (u : P.LocalSolutionOn (⟨a, le_rfl, hab⟩ : Icc a b))
    (hF : Continuous P.forcing) :
    ‖u.toFun b‖ ^ 2 + 2 * ∫ t in a..b, P.system.diffusion (u.toFun t) (u.toFun t) =
      ‖P.initial‖ ^ 2 + 2 * ∫ t in a..b, P.forcing t (u.toFun t) := by
  have hD : IntervalIntegrable
      (fun t => P.system.diffusion (u.toFun t) (u.toFun t)) volume a b :=
    ContinuousOn.intervalIntegrable_of_Icc hab
      (P.system.diffusion.continuous₂.comp_continuousOn (u.continuousOn.prodMk u.continuousOn))
  have hW : IntervalIntegrable (fun t => P.forcing t (u.toFun t)) volume a b :=
    ContinuousOn.intervalIntegrable_of_Icc hab (hF.continuousOn.clm_apply u.continuousOn)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    (u.continuousOn.norm.pow 2)
    (fun t ht => (u.energy_hasDerivWithinAt (mem_Icc_of_Ioo ht)).hasDerivAt
      (Icc_mem_nhds ht.1 ht.2)) ((hD.const_mul (-2)).add (hW.const_mul 2))
  rw [intervalIntegral.integral_add (hD.const_mul (-2)) (hW.const_mul 2),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hFTC
  simp only [Pi.pow_apply] at hFTC
  rw [u.initial] at hFTC
  linarith

end VariationalGalerkinProblem
end FlowAnalysis.FiniteGalerkinODE
