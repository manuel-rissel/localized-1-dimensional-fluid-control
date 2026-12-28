/-
Copyright (c) 2026 PDEAtlas Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PDEAtlas Team
-/

module

/- Modified for this project from PDEAtlas, revision
c11d50e04cce483dad4da0d43d70e4bbec6150da, in
PDE/Analysis/Evolution/Compactness/AubinLions/TemporalCompactness.lean.
The first three lemmas use a closed time interval and the pinned Mathlib API.
The subsequent results connect the scalar compactness estimate to the
velocity-mode equations and the spatial compactness theorem. -/

public import Boundary.QuadraticLimit
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
public import PDE.Analysis.MeasureTheory.LpNorm

/-!
# Time compactness for forced Galerkin velocities

The derivative estimate may depend on the mode. For a fixed mode the
integrated evolution gives a common square-root modulus and hence compact
closure in the uniform norm. The passage to L² in time then allows use of
the spectral tail bound on the whole interval.
-/
@[expose] public noncomputable section
open MeasureTheory Set Filter
open scoped BoundedContinuousFunction ENNReal InnerProductSpace Topology

namespace LocalizedBoundary.GalerkinTime
/-- Between two points of `[a, b]`, Lebesgue measure restricted to `uIoc s t` is at most its
restriction to `[a, b]`. -/
private theorem restrict_uIoc_le {a b s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    volume.restrict (uIoc s t) ≤ volume.restrict (Icc a b) :=
  Measure.restrict_mono_set _ fun r hr ↦ by
    rcases mem_uIoc.mp hr with h | h
    exacts [⟨(hs.1.trans_lt h.1).le, h.2.trans ht.2⟩, ⟨(ht.1.trans_lt h.1).le, h.2.trans hs.2⟩]

/--
An `L²(a,b;E)` trajectory has a one-half Hölder bound on each interval
integral:

`‖∫ₛᵗ f(r) dr‖ ≤ |t-s|¹ᐟ² ‖f‖_{L²(a,b;E)}`.
-/
theorem norm_intervalIntegral_coeFn_L2_restrict_Icc_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b s t : ℝ}
    (f : Lp E 2 (volume.restrict (Icc a b)))
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    ‖∫ r in s..t, f r‖ ≤ √|t - s| * ‖f‖ := by
  let ν := volume.restrict (uIoc s t)
  have hνμ : ν ≤ volume.restrict (Icc a b) := restrict_uIoc_le hs ht
  have hOne : MemLp (fun _ : ℝ ↦ (1 : ℝ)) 2 ν :=
    (memLp_const_iff (by norm_num) (by norm_num)).2 (Or.inr (by simp [ν]))
  have hholder := integral_mul_norm_le_Lp_mul_Lq (μ := ν) Real.HolderConjugate.two_two
    (by simpa only [ENNReal.ofReal_ofNat] using ((Lp.memLp f).mono_measure hνμ).norm)
    (by simpa only [ENNReal.ofReal_ofNat] using hOne)
  have hsqrt : √(∫ r, ‖f r‖ ^ 2 ∂ν) ≤ ‖f‖ := by
    rw [← abs_norm f, ← Real.sqrt_sq_eq_abs, Lp.norm_sq_eq_integral_norm_sq f]
    exact Real.sqrt_le_sqrt (integral_mono_measure hνμ (ae_of_all _ fun _ ↦ sq_nonneg _)
      ((Lp.memLp f).integrable_norm_pow (by norm_num)))
  calc ‖∫ r in s..t, f r‖ ≤ ∫ r in uIoc s t, ‖f r‖ :=
        intervalIntegral.norm_integral_le_integral_norm_uIoc
    _ = ∫ r, ‖‖f r‖‖ * ‖(1 : ℝ)‖ ∂ν := by simp [ν]
    _ ≤ √(∫ r, ‖‖f r‖‖ ^ 2 ∂ν) * √(∫ r, ‖(1 : ℝ)‖ ^ 2 ∂ν) := by
        simpa [Real.rpow_two, one_div, Real.sqrt_eq_rpow] using hholder
    _ = √(∫ r, ‖f r‖ ^ 2 ∂ν) * √|t - s| := by simp [ν, measureReal_def, Real.volume_uIoc]
    _ ≤ √|t - s| * ‖f‖ := by rw [mul_comm]; gcongr

/--
A uniformly bounded family of continuous curves into a proper normed space
with a common one-half Hölder modulus has compact closure in the uniform norm.

This is the Arzelà–Ascoli step used for fixed finite-dimensional Galerkin
trajectories in the Aubin–Lions argument.
-/
theorem isCompact_closure_boundedContinuousFunction_of_sqrt_modulus
    {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    {a b M C : ℝ}
    (A : Set (Icc a b →ᵇ E))
    (hrange : ∀ f ∈ A, ∀ t, ‖f t‖ ≤ M)
    (hmod : ∀ f ∈ A, ∀ s t,
      ‖f t - f s‖ ≤ C * √|(t : ℝ) - s|) :
    IsCompact (closure A) := by
  apply BoundedContinuousFunction.arzela_ascoli (Metric.closedBall (0 : E) M)
    (isCompact_closedBall (0 : E) M) A
  · intro f t hf
    simpa only [Metric.mem_closedBall, dist_zero_right] using hrange f hf t
  · refine Metric.equicontinuous_of_continuity_modulus (fun r ↦ C * √r) ?_ _ fun s t f ↦ ?_
    · simpa only [ContinuousAt, Real.sqrt_zero, mul_zero] using
        continuousAt_const.fun_mul (f := fun _ : ℝ ↦ C) (Real.continuous_sqrt.continuousAt (x := 0))
    · simpa only [Subtype.dist_eq, dist_eq_norm, norm_sub_rev, Real.norm_eq_abs] using
        hmod f.1 f.2 t s


set_option maxHeartbeats 900000 in
/-- A separate estimate for each coefficient suffices. Neither the initial
value nor the derivative needs to converge before extracting a subsequence. -/
theorem coefficient_compact {a b M C : ℝ} (hab : a ≤ b)
    (v : ℕ → Lp ℝ 2 (volume.restrict (Icc a b)))
    (h : ∀ n, ∃ c : ℝ, ∃ R : Lp ℝ 2 (volume.restrict (Icc a b)),
      ‖c‖ ≤ M ∧ ‖R‖ ≤ C ∧
      ⇑(v n) =ᵐ[volume.restrict (Icc a b)] fun t => c + ∫ s in a..t, R s) :
    IsCompact (closure (range v)) := by
  choose c R h₁ h₂ he using h
  have ha : a ∈ Icc a b := left_mem_Icc.mpr hab
  have hi (n : ℕ) : IntegrableOn (⇑(R n)) (uIcc a b) := by
    rw [uIcc_of_le hab]
    exact (Lp.memLp _).integrable (by norm_num)
  have hit (n : ℕ) (t : Icc a b) : IntervalIntegrable (⇑(R n)) volume a t := by
    apply (hi n).intervalIntegrable.mono_set
    rw [uIcc_of_le t.property.1, uIcc_of_le hab]
    exact Icc_subset_Icc le_rfl t.property.2
  have hc (n : ℕ) : ContinuousOn (fun t => c n + ∫ s in a..t, R n s) (Icc a b) := by
    have hk := intervalIntegral.continuousOn_primitive_interval (hi n)
    rw [uIcc_of_le hab] at hk
    exact continuousOn_const.add hk
  let f (n : ℕ) : Icc a b →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact
    ⟨_, (hc n).domRestrict⟩
  have hf (n : ℕ) (t : Icc a b) : f n t = c n + ∫ s in a..t, R n s := rfl
  have hk : IsCompact (closure (range f)) := by
    apply isCompact_closure_boundedContinuousFunction_of_sqrt_modulus
      (M := M + √(b-a) * C) (C := C)
    · rintro _ ⟨n, rfl⟩ t
      rw [hf]
      refine (norm_add_le _ _).trans (add_le_add (h₁ n) ?_)
      refine (norm_intervalIntegral_coeFn_L2_restrict_Icc_le (R n) ha t.property).trans ?_
      rw [abs_of_nonneg (sub_nonneg.mpr t.property.1)]
      exact mul_le_mul (Real.sqrt_le_sqrt (sub_le_sub t.property.2 le_rfl)) (h₂ n)
        (norm_nonneg _) (Real.sqrt_nonneg _)
    · rintro _ ⟨n, rfl⟩ s t
      rw [hf, hf, add_sub_add_left_eq_sub, intervalIntegral.integral_interval_sub_left
        (hit n t) (hit n s), mul_comm C]
      exact (norm_intervalIntegral_coeFn_L2_restrict_Icc_le (R n) s.property t.property).trans
        (mul_le_mul_of_nonneg_left (h₂ n) (Real.sqrt_nonneg _))
  let P : C(ℝ, Icc a b) := ⟨projIcc a b hab, continuous_projIcc⟩
  let L := fun g : Icc a b →ᵇ ℝ =>
    BoundedContinuousFunction.toLp 2 (volume.restrict (Icc a b)) ℝ (g.compContinuous P)
  have hL : Continuous L :=
    (BoundedContinuousFunction.toLp 2 (volume.restrict (Icc a b)) ℝ).continuous.comp
      (BoundedContinuousFunction.continuous_compContinuous P)
  apply (hk.image hL).closure_of_subset
  rintro _ ⟨n, rfl⟩
  refine ⟨f n, subset_closure (mem_range_self _), ?_⟩
  apply Lp.ext
  filter_upwards [BoundedContinuousFunction.coeFn_toLp 2 (volume.restrict (Icc a b)) ℝ
    ((f n).compContinuous P), ae_restrict_mem measurableSet_Icc, he n] with t ht hT heq
  refine ht.trans (Eq.trans ?_ heq.symm)
  change f n (P t) = _
  rw [show P t = ⟨t,hT⟩ from projIcc_of_mem hab hT]
  exact hf n _

end LocalizedBoundary.GalerkinTime

namespace LocalizedBoundary
open Spatial Free

variable {Ω Γ : Set Plane} {μ : Measure ℝ} {K : ℝ}

/-- The spatial interpolation inequality in the energy variables. -/
structure VelocityInterpolation (Ω : Set Plane) (K : ℝ) : Prop where
  nonneg : 0 ≤ K
  integrable (v : X Ω) : IntegrableOn (fun x => ‖val Ω v x‖ ^ 4) Ω
  estimate (v : X Ω) :
    (∫ x in Ω, ‖val Ω v x‖ ^ 4) ≤ (K * ‖val Ω v‖ * ‖curl Ω v‖)^2

namespace VelocityInterpolation
variable (l : VelocityInterpolation Ω K)
include l

private theorem sq_mem (v : X Ω) :
    MemLp (fun x => ‖val Ω v x‖ ^ 2) 2 (volume.restrict Ω) := by
  apply (memLp_two_iff_integrable_sq
    ((Lp.aestronglyMeasurable (val Ω v)).norm.pow 2)).mpr
  simpa [Pi.pow_apply, ← pow_mul, IntegrableOn] using l.integrable v

omit l in
private theorem row_le (i : Fin 2) (v w : X Ω) (x : Plane) :
    ‖val Ω v x i • val Ω w x‖ ^ 2 ≤ ‖val Ω v x‖ ^ 2 * ‖val Ω w x‖ ^ 2 := by
  rw [norm_smul, mul_pow]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le _ i) _) (sq_nonneg _)

theorem row_mem (i : Fin 2) (v w : X Ω) :
    MemLp (fun x => val Ω v x i • val Ω w x) 2 (volume.restrict Ω) := by
  have h : AEStronglyMeasurable (fun x => val Ω v x i) (volume.restrict Ω) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable _)
  have hm := h.smul (Lp.aestronglyMeasurable (val Ω w))
  apply (memLp_two_iff_integrable_sq_norm hm).mpr
  apply ((l.sq_mem v).integrable_mul (l.sq_mem w)).mono' (hm.norm.pow 2)
  filter_upwards with x
  simp only [Pi.pow_apply, Real.norm_of_nonneg (sq_nonneg _)]
  exact row_le i v w x

/-- The i-th vector row of the product of two velocities. -/
def row (l : VelocityInterpolation Ω K) (i : Fin 2) (v w : X Ω) : H Ω := (l.row_mem i v w).toLp _

theorem row_ae (i : Fin 2) (v w : X Ω) :
    ⇑(l.row i v w) =ᵐ[volume.restrict Ω] fun x => val Ω v x i • val Ω w x :=
  (l.row_mem i v w).coeFn_toLp

omit l in
/-- Interpolation bound for the square of the spatial L⁴ norm. -/
def Q (K : ℝ) (v : X Ω) := K * ‖val Ω v‖ * ‖curl Ω v‖

set_option maxHeartbeats 900000 in
theorem row_norm (i : Fin 2) (v w : X Ω) :
    ‖l.row i v w‖ ≤ √(Q K v * Q K w) := by
  have hK := l.nonneg
  have hs (u : X Ω) : √(∫ x in Ω, ‖val Ω u x‖ ^ 4) ≤ Q K u :=
    Real.sqrt_le_iff.mpr ⟨by unfold Q; positivity, l.estimate u⟩
  have hh := integral_mul_norm_le_Lp_mul_Lq (μ := volume.restrict Ω)
    Real.HolderConjugate.two_two (f := fun x => ‖val Ω v x‖ ^ 2)
      (g := fun x => ‖val Ω w x‖ ^ 2)
      (by simpa only [ENNReal.ofReal_ofNat] using l.sq_mem v)
      (by simpa only [ENNReal.ofReal_ofNat] using l.sq_mem w)
  apply Real.le_sqrt_of_sq_le
  rw [Lp.norm_sq_eq_integral_norm_sq]
  refine (integral_mono_ae ((Lp.memLp (l.row i v w)).integrable_norm_pow (by norm_num))
    ((l.sq_mem v).integrable_mul (l.sq_mem w)) ?_).trans ?_
  · filter_upwards [l.row_ae i v w] with x hx
    rw [hx]
    exact row_le i v w x
  · refine le_trans ?_ (mul_le_mul (hs v) (hs w) (Real.sqrt_nonneg _) (by unfold Q; positivity))
    simpa [Real.rpow_two, Real.norm_of_nonneg (sq_nonneg _), ← pow_mul,
      one_div, Real.sqrt_eq_rpow] using hh

set_option maxHeartbeats 900000 in
theorem continuous_stress (i : Fin 2) : Continuous fun v => l.row i v v := by
  have hd (v w : X Ω) : l.row i v v - l.row i w w = l.row i (v-w) v + l.row i w (v-w) := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub (l.row i v v) (l.row i w w),
        Lp.coeFn_add (l.row i (v-w) v) (l.row i w (v-w)),
        l.row_ae i v v, l.row_ae i w w, l.row_ae i (v-w) v, l.row_ae i w (v-w),
        Lp.coeFn_sub (val Ω v) (val Ω w)] with x h₁ h₂ h₃ h₄ h₅ h₆ h₇
    rw [h₁,h₂,Pi.sub_apply,Pi.add_apply,h₃,h₄,h₅,h₆,map_sub,h₇,Pi.sub_apply,PiLp.sub_apply,
      sub_smul,smul_sub]
    abel
  apply continuous_iff_continuousAt.mpr
  intro w
  let D (v : X Ω) := √(Q K (v-w) * Q K v) + √(Q K w * Q K (v-w))
  have hD : Continuous D := by unfold D Q; fun_prop
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (g := D) ?_ ?_
  · intro v
    rw [hd]
    exact (norm_add_le _ _).trans
      (add_le_add (l.row_norm i (v-w) v) (l.row_norm i w (v-w)))
  · simpa [show D w = 0 by simp [D,Q]] using hD.tendsto w

theorem stress_estimate {E : ℝ} (i : Fin 2) (v : X Ω) (hv : ‖val Ω v‖ ≤ E) :
    ‖l.row i v v‖ ≤ K * E * ‖curl Ω v‖ := by
  have hK := l.nonneg
  refine (l.row_norm i v v).trans ?_
  rw [← sq, Real.sqrt_sq (by unfold Q; positivity)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv hK) (norm_nonneg _)

theorem stress_mem {E : ℝ} (i : Fin 2) (u : Lp (X Ω) 2 μ)
    (he : ∀ᵐ t ∂μ, ‖val Ω (u t)‖ ≤ E) :
    MemLp (fun t => l.row i (u t) (u t)) 2 μ := by
  apply (Lp.memLp ((curl Ω).compLpL 2 μ u)).of_le_mul (c := K * E)
    ((l.continuous_stress i).comp_aestronglyMeasurable (Lp.aestronglyMeasurable _))
  filter_upwards [he, (curl Ω).coeFn_compLpL u] with t ht hc
  rw [hc]
  exact l.stress_estimate i _ ht

/-- The stress is constructed from the velocity, with no independent
compactness or integrability assumption on the nonlinear term. -/
def stress (l : VelocityInterpolation Ω K) {E : ℝ} (i : Fin 2) (u : Lp (X Ω) 2 μ)
    (he : ∀ᵐ t ∂μ, ‖val Ω (u t)‖ ≤ E) : Lp (H Ω) 2 μ :=
  (l.stress_mem i u he).toLp _

set_option maxHeartbeats 950000 in
theorem stress_bound {E : ℝ} (i : Fin 2) (u : Lp (X Ω) 2 μ)
    (he : ∀ᵐ t ∂μ, ‖val Ω (u t)‖ ≤ E) :
    ‖l.stress i u he‖ ≤ K * E * ‖(curl Ω).compLpL 2 μ u‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [he, (curl Ω).coeFn_compLpL u, (l.stress_mem i u he).coeFn_toLp]
    with t ht hc hs
  rw [stress, hs, hc]
  exact l.stress_estimate i _ ht

end VelocityInterpolation

namespace Domain

variable (h : Domain Ω Γ) (m : DirichletModes Ω)

/-- The H¹ representative of the i-th velocity mode. -/
def modeJet (i : m.ι) : X Ω :=
  reconstruction h.curl_bijective ((-√(m.l i)) • m.e i)

theorem modeJet_val (i : m.ι) : val Ω (h.modeJet m i) = (m.velocity i).val :=
  m.velocity_curl h.isOpen (h2_of_smooth h.isOpen h.bounded h.smooth) h.curl_bijective i

theorem modeJet_curl (i : m.ι) : curl Ω (h.modeJet m i) = (-√(m.l i)) • m.e i :=
  curl_reconstruction _ _

variable (l : VelocityInterpolation Ω K) (ν : ℝ)

/-- Right-hand side of the velocity equation tested against a mode.
Integration by parts moves the derivative in the transport term to
the mode and gives the positive sign in front of the stress. -/
def modalRHS (F : Lp (H Ω) 2 μ) (i : m.ι) (u : Lp (X Ω) 2 μ) {E : ℝ}
    (he : ∀ᵐ t ∂μ, ‖val Ω (u t)‖ ≤ E) : Lp ℝ 2 μ :=
  (innerSL ℝ (m.velocity i).val).compLpL 2 μ F +
    (∑ j : Fin 2, (innerSL ℝ ((h.modeJet m i).val j.succ)).compLpL 2 μ (l.stress j u he)) -
    ν • (innerSL ℝ (curl Ω (h.modeJet m i))).compLpL 2 μ ((curl Ω).compLpL 2 μ u)

set_option maxHeartbeats 1000000 in
/-- The norm of the derivative is bounded independently of the truncation.
The constant is allowed to depend on the individual test mode. -/
theorem modalRHS_bound (F : Lp (H Ω) 2 μ) (i : m.ι) {E M : ℝ} (hE : 0 ≤ E)
    (u : ℕ → Lp (X Ω) 2 μ) (he : ∀ n, ∀ᵐ t ∂μ, ‖val Ω (u n t)‖ ≤ E)
    (hb : ∀ n, ‖(curl Ω).compLpL 2 μ (u n)‖ ≤ M) :
    ∃ C : ℝ, ∀ n, ‖h.modalRHS m l ν F i (u n) (he n)‖ ≤ C := by
  let A := (innerSL ℝ (m.velocity i).val).compLpL 2 μ F
  let B (j : Fin 2) := (innerSL ℝ ((h.modeJet m i).val j.succ)).compLpL 2 μ
  let D := (innerSL ℝ (curl Ω (h.modeJet m i))).compLpL 2 μ
  refine ⟨‖A‖ + (∑ j : Fin 2, ‖B j‖ * (K * E * M)) + ‖ν‖ * (‖D‖ * M), ?_⟩
  intro n
  unfold modalRHS
  refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add le_rfl ((norm_sum_le _ _).trans (Finset.sum_le_sum ?_)))) ?_)
  · intro j _
    refine ((B j).le_opNorm _).trans (mul_le_mul_of_nonneg_left
      ((l.stress_bound j _ (he n)).trans ?_) (norm_nonneg _))
    exact mul_le_mul_of_nonneg_left (hb n) (mul_nonneg l.nonneg hE)
  · rw [norm_smul]
    exact mul_le_mul_of_nonneg_left ((D.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (hb n) (norm_nonneg _))) (norm_nonneg _)

variable {a b : ℝ} {E M : ℝ}
local notation "τ" => (volume.restrict (Icc a b))

/-- Integrated projected equations on the retained modes, and zero
coefficients on the omitted modes. The forcing is fixed for all n. -/
def GalerkinMomentum (s : ℕ → Finset m.ι) (u₀ : H Ω) (F : Lp (H Ω) 2 τ)
    (u : ℕ → Lp (X Ω) 2 τ) (he : ∀ n, ∀ᵐ t ∂τ, ‖val Ω (u n t)‖ ≤ E) : Prop :=
  ∀ n i, (i ∈ s n →
    ⇑(m.timeCoefficient i (u n)) =ᵐ[τ]
      fun t => ⟪(m.velocity i).val, u₀⟫_ℝ +
        ∫ r in a..t, h.modalRHS m l ν F i (u n) (he n) r) ∧
    (i ∉ s n → m.timeCoefficient i (u n) = 0)

set_option maxHeartbeats 1200000 in
theorem galerkin_coefficients (hab : a ≤ b) (hE : 0 ≤ E)
    (s : ℕ → Finset m.ι) (u₀ : H Ω) (F : Lp (H Ω) 2 τ)
    (u : ℕ → Lp (X Ω) 2 τ) (he : ∀ n, ∀ᵐ t ∂τ, ‖val Ω (u n t)‖ ≤ E)
    (hb : ∀ n, ‖(curl Ω).compLpL 2 τ (u n)‖ ≤ M)
    (heq : h.GalerkinMomentum m l ν s u₀ F u he) (i : m.ι) :
    IsCompact (closure (range (fun n => m.timeCoefficient i (u n)))) := by
  obtain ⟨C,hC⟩ := h.modalRHS_bound m l ν F i hE u he hb
  let c := ⟪(m.velocity i).val, u₀⟫_ℝ
  apply GalerkinTime.coefficient_compact (M := ‖c‖) (C := C) hab
  intro n
  by_cases hi : i ∈ s n
  · exact ⟨c, _, le_rfl, hC n, (heq n i).1 hi⟩
  · refine ⟨0, 0, by rw [norm_zero]; exact norm_nonneg _,
      by rw [norm_zero]; exact (norm_nonneg _).trans (hC n), ?_⟩
    rw [(heq n i).2 hi]
    filter_upwards [Lp.coeFn_zero ℝ 2 τ, ae_restrict_mem measurableSet_Icc] with t ht hT
    have hz : ⇑(0 : Lp ℝ 2 τ) =ᵐ[volume.restrict (uIoc a t)] 0 :=
      (Lp.coeFn_zero ℝ 2 τ).filter_mono
        (ae_mono (GalerkinTime.restrict_uIoc_le (left_mem_Icc.mpr hab) hT))
    rw [ht, intervalIntegral.integral_congr_ae_restrict hz]
    simp

set_option maxHeartbeats 1200000 in
/-- On a fixed time interval the energy bounds, spatial interpolation
and projected momentum equations imply strong L² compactness and
convergence of the tested transport term. The prescribed force can be
any element of L² in time and space. -/
theorem galerkin_momentum_limit (hab : a ≤ b) (hE : 0 ≤ E)
    (s : ℕ → Finset m.ι) (u₀ : H Ω) (F : Lp (H Ω) 2 τ)
    (u : ℕ → Lp (X Ω) 2 τ) (he : ∀ n, ∀ᵐ t ∂τ, ‖val Ω (u n t)‖ ≤ E)
    (hb : ∀ n, ‖(curl Ω).compLpL 2 τ (u n)‖ ≤ M)
    (heq : h.GalerkinMomentum m l ν s u₀ F u he) :
    ∃ (σ : ℕ → ℕ) (v : Lp (H Ω) 2 τ), StrictMono σ ∧
      Tendsto (fun n => (val Ω).compLpL 2 τ (u (σ n))) atTop (𝓝 v) ∧
      ∀ (φ : Plane → Vec) (χ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        Continuous χ → HasCompactSupport χ → ∀ i : Fin 2,
        let q := fun x => fderiv ℝ φ x (axis i)
        Tendsto (fun n => ∫ t, advective i q χ ((val Ω).compLpL 2 τ (u (σ n))) t ∂τ)
          atTop (𝓝 (∫ t, advective i q χ v t ∂τ)) :=
  h.galerkin_nonlinear m u hb (h.galerkin_coefficients m l ν hab hE s u₀ F u he hb heq)

end Domain
end LocalizedBoundary
