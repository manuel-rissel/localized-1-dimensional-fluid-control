module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Const
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Inlet coordinates and recovery of the incoming vorticity

The inlet label in this file is the rescaled arclength `y = λ` in (1,2).
The coordinate `x` measures displacement within one pulse. The function
`pulseSignal` is the partial derivative of the pulse primitive. The resulting
integral identity, smoothness and support hold jointly in time and displacement.
-/

@[expose] public section
noncomputable section

namespace LocalizedBoundary
open Set MeasureTheory

/-- The displacement threshold for particles retained in a cycle. -/
def inletThreshold (y : ℝ) : ℝ := 1 - y / 4

/-- The inlet label corresponding to the threshold `x`. -/
def inletLabel (x : ℝ) : ℝ := 4 * (1 - x)

theorem inletLabel_threshold (y : ℝ) : inletLabel (inletThreshold y) = y := by
  unfold inletLabel inletThreshold
  ring

theorem threshold_inletLabel (x : ℝ) : inletThreshold (inletLabel x) = x := by
  unfold inletThreshold inletLabel
  ring

theorem inletThreshold_mem {y : ℝ} (hy : y ∈ Ioo (1 : ℝ) 2) :
    inletThreshold y ∈ Ioo (1/2 : ℝ) (3/4) := by
  rcases hy with ⟨h₁,h₂⟩
  unfold inletThreshold
  constructor <;> linarith

theorem inletThreshold_bijective :
    BijOn inletThreshold (Ioo (1 : ℝ) 2) (Ioo (1/2 : ℝ) (3/4)) := by
  refine ⟨fun _ hy => inletThreshold_mem hy, ?_, ?_⟩
  · exact (show Function.LeftInverse inletLabel inletThreshold from
      inletLabel_threshold).injective.injOn
  · rintro x ⟨h₁,h₂⟩
    exact ⟨inletLabel x, by unfold inletLabel; constructor <;> linarith, threshold_inletLabel x⟩

/-- Transform displacement back to the inlet label, keeping the time fixed. -/
def toInlet (p : ℝ × ℝ) : ℝ × ℝ := (p.1, inletLabel p.2)

/-- Change coordinates in the opposite direction. -/
def toPulse (p : ℝ × ℝ) : ℝ × ℝ := (p.1, inletThreshold p.2)

theorem toInlet_smooth : ContDiff ℝ (⊤ : ℕ∞) toInlet :=
  contDiff_fst.prodMk (contDiff_const.mul (contDiff_const.sub contDiff_snd))

theorem toPulse_smooth : ContDiff ℝ (⊤ : ℕ∞) toPulse :=
  contDiff_fst.prodMk (contDiff_const.sub (contDiff_snd.div_const 4))

/-- The primitive in the displacement variable, extended by zero off the data.
Lean's convention `0 / 0 = 0` agrees here with smooth extension by zero. -/
def pulsePrimitive (f : ℝ → ℝ) (B : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  p.2 * B (toInlet p) / f (toInlet p).2

/-- The displacement derivative at fixed time. -/
def pulseSignal (f : ℝ → ℝ) (B : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  fderiv ℝ (pulsePrimitive f B) p (0,1)

variable {S : ℝ} {f : ℝ → ℝ} {B : ℝ × ℝ → ℝ}

theorem pulsePrimitive_support (f : ℝ → ℝ) (B : ℝ × ℝ → ℝ) :
    tsupport (pulsePrimitive f B) ⊆ toInlet ⁻¹' tsupport B := by
  apply closure_minimal _ ((isClosed_tsupport B).preimage toInlet_smooth.continuous)
  intro p hp
  change pulsePrimitive f B p ≠ 0 at hp
  apply subset_tsupport B
  change B (toInlet p) ≠ 0
  intro he
  apply hp
  simp only [pulsePrimitive,he,mul_zero,zero_div]

theorem pulsePrimitive_smooth (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hp : ∀ y ∈ Ioo (1 : ℝ) 2, 0 < f y)
    (hB : ContDiff ℝ (⊤ : ℕ∞) B) (hs : tsupport B ⊆ Ioo 0 S ×ˢ Ioo 1 2) :
    ContDiff ℝ (⊤ : ℕ∞) (pulsePrimitive f B) := by
  apply contDiff_iff_contDiffAt.mpr
  intro p
  by_cases h : p ∈ tsupport (pulsePrimitive f B)
  · have hy : (toInlet p).2 ∈ Ioo (1 : ℝ) 2 := (hs (pulsePrimitive_support f B h)).2
    have hn : ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ => q.2 * B (toInlet q)) :=
      contDiff_snd.mul (hB.comp toInlet_smooth)
    have hd : ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ => f (toInlet q).2) :=
      hf.comp toInlet_smooth.snd
    exact hn.contDiffAt.div hd.contDiffAt (hp _ hy).ne'
  · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.mp h)

theorem pulseSignal_support (f : ℝ → ℝ) (B : ℝ × ℝ → ℝ) :
    tsupport (pulseSignal f B) ⊆ toPulse '' tsupport B := by
  intro p hp
  have hq : p ∈ tsupport (pulsePrimitive f B) := tsupport_fderiv_apply_subset ℝ (0,1) hp
  refine ⟨toInlet p, pulsePrimitive_support f B hq, ?_⟩
  simp only [toInlet, toPulse, threshold_inletLabel, Prod.mk.eta]

theorem pulseSignal_compact (f : ℝ → ℝ) (hc : HasCompactSupport B) :
    HasCompactSupport (pulseSignal f B) := by
  have h : IsCompact (tsupport B) := hc
  exact (h.image toPulse_smooth.continuous).of_isClosed_subset
    (isClosed_tsupport _) (pulseSignal_support f B)

theorem pulseSignal_localized (f : ℝ → ℝ) (hs : tsupport B ⊆ Ioo 0 S ×ˢ Ioo 1 2) :
    tsupport (pulseSignal f B) ⊆ Ioo 0 S ×ˢ Ioo (1/2) (3/4) := by
  intro p hp
  obtain ⟨q,hq,rfl⟩ := pulseSignal_support f B hp
  exact ⟨(hs hq).1, inletThreshold_mem (hs hq).2⟩

theorem pulseSignal_smooth (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hp : ∀ y ∈ Ioo (1 : ℝ) 2, 0 < f y)
    (hB : ContDiff ℝ (⊤ : ℕ∞) B) (hs : tsupport B ⊆ Ioo 0 S ×ˢ Ioo 1 2) :
    ContDiff ℝ (⊤ : ℕ∞) (pulseSignal f B) :=
  ((pulsePrimitive_smooth hf hp hB hs).fderiv_right (by simp)).clm_apply contDiff_const

theorem pulseSignal_derivative (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hp : ∀ y ∈ Ioo (1 : ℝ) 2, 0 < f y)
    (hB : ContDiff ℝ (⊤ : ℕ∞) B) (hs : tsupport B ⊆ Ioo 0 S ×ˢ Ioo 1 2)
    (s x : ℝ) :
    HasDerivAt (fun t => pulsePrimitive f B (s,t)) (pulseSignal f B (s,x)) x :=
  ((pulsePrimitive_smooth hf hp hB hs).differentiable (by simp) (s,x)).hasFDerivAt.comp_hasDerivAt x
    ((hasDerivAt_const x s).prodMk (hasDerivAt_id x))

/-- The retained amount in a cycle equals the desired steady inflow.
The integral is the Lebesgue interval integral, not an assumed antiderivative. -/
theorem pulseSignal_integral (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hp : ∀ y ∈ Ioo (1 : ℝ) 2, 0 < f y)
    (hB : ContDiff ℝ (⊤ : ℕ∞) B) (hs : tsupport B ⊆ Ioo 0 S ×ˢ Ioo 1 2)
    (s : ℝ) {y : ℝ} (hy : y ∈ Ioo (1 : ℝ) 2) :
    (f y)^2 * (∫ x in (0 : ℝ)..inletThreshold y, pulseSignal f B (s,x)) =
      inletThreshold y * f y * B (s,y) := by
  have ha : Continuous (fun x : ℝ => pulseSignal f B (s,x)) :=
    (pulseSignal_smooth hf hp hB hs).continuous.comp (continuous_const.prodMk continuous_id)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => pulseSignal_derivative hf hp hB hs s x) (ha.intervalIntegrable 0 (inletThreshold y))
  rw [h]
  simp only [pulsePrimitive, toInlet, inletLabel_threshold, zero_mul, zero_div, sub_zero]
  have hfy := (hp y hy).ne'
  field_simp

/-- Invert the cyclic inflow operator on smooth compactly supported data. -/
theorem primitive_inversion (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hp : ∀ y ∈ Ioo (1 : ℝ) 2, 0 < f y)
    (hB : ContDiff ℝ (⊤ : ℕ∞) B) (hc : HasCompactSupport B)
    (hs : tsupport B ⊆ Ioo 0 S ×ˢ Ioo 1 2) :
    ∃ a : ℝ × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) a ∧ HasCompactSupport a ∧
      tsupport a ⊆ Ioo 0 S ×ˢ Ioo (1/2) (3/4) ∧
      ∀ s : ℝ, ∀ y ∈ Ioo (1 : ℝ) 2,
        (f y)^2 * (∫ x in (0 : ℝ)..(1-y/4), a (s,x)) = (1-y/4) * f y * B (s,y) :=
  ⟨pulseSignal f B, pulseSignal_smooth hf hp hB hs, pulseSignal_compact f hc,
    pulseSignal_localized f hs, fun s _ hy => pulseSignal_integral hf hp hB hs s hy⟩

/-- Cancellation of the flux for every linear combination of the two profiles.
Here μ can be arclength on the entire boundary. -/
theorem profiles_zero_flux {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
    {f g lam : Y → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (hw : Integrable (fun y => lam y * f y) μ)
    (hfn : (∫ y, f y ∂μ) = 1) (hgn : (∫ y, g y ∂μ) = 1) (α β : ℝ) :
    let m := ∫ y, lam y * f y ∂μ
    (∫ y, α * (g y - f y) + β * (m * g y - lam y * f y) ∂μ) = 0 := by
  intro m
  rw [integral_add ((hg.sub' hf).const_mul α) (((hg.const_mul m).sub' hw).const_mul β),
    integral_const_mul, integral_const_mul, integral_sub hg hf, integral_sub (hg.const_mul m) hw,
    integral_const_mul, hgn, hfn]
  simp [m]

/-- The same encoding works for affine families of incoming data. -/
theorem pulseSignal_affine {G : ℝ × ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hp : ∀ y ∈ Ioo (1 : ℝ) 2, 0 < f y)
    (hB : ContDiff ℝ (⊤ : ℕ∞) B) (hs : tsupport B ⊆ Ioo 0 S ×ˢ Ioo 1 2)
    (hG : ContDiff ℝ (⊤ : ℕ∞) G) (ht : tsupport G ⊆ Ioo 0 S ×ˢ Ioo 1 2) (c : ℝ) :
    pulseSignal f (fun p => B p + c * G p) =
      fun p => pulseSignal f B p + c * pulseSignal f G p := by
  have hq : pulsePrimitive f (fun p => B p + c * G p) =
      fun p => pulsePrimitive f B p + c * pulsePrimitive f G p := by
    funext p
    unfold pulsePrimitive
    ring
  funext p
  unfold pulseSignal
  rw [hq]
  have h₁ := (pulsePrimitive_smooth hf hp hB hs).differentiable (by simp) p
  have h₂ := (pulsePrimitive_smooth hf hp hG ht).differentiable (by simp) p
  rw [fderiv_fun_add h₁ (h₂.const_mul c), fderiv_const_mul h₂ c]
  simp

/-- Position of a particle along the first pulse, as a function of pulse time. -/
def displacement (ρ : ℝ → ℝ) (θ : ℝ) : ℝ := (5 / 4) * ∫ t in (0:ℝ)..θ, ρ t

variable {ρ : ℝ → ℝ}

theorem displacement_derivative (hρ : Continuous ρ) (θ : ℝ) :
    HasDerivAt (displacement ρ) (5 / 4 * ρ θ) θ :=
  (intervalIntegral.integral_hasDerivAt_right (hρ.intervalIntegrable 0 θ)
    hρ.aestronglyMeasurable.stronglyMeasurableAtFilter hρ.continuousAt).const_mul (5/4)

theorem displacement_smooth (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) :
    ContDiff ℝ (⊤ : ℕ∞) (displacement ρ) := by
  have hd : deriv (displacement ρ) = fun t => 5/4 * ρ t :=
    funext fun θ => (displacement_derivative hρ.continuous θ).deriv
  apply contDiff_infty_iff_deriv.mpr
  refine ⟨fun θ => (displacement_derivative hρ.continuous θ).differentiableAt, ?_⟩
  rw [hd]
  exact contDiff_const.mul hρ

theorem displacement_left (hρs : Function.support ρ ⊆ Ioo 0 1) {θ : ℝ} (h : θ ≤ 0) :
    displacement ρ θ = 0 := by
  have hzero : (∫ t in (0:ℝ)..θ, ρ t) = ∫ _ in (0:ℝ)..θ, (0:ℝ) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_ge h] at ht
    by_contra hh
    exact (not_lt_of_ge ht.2) (hρs hh).1
  simp [displacement,hzero]

theorem displacement_right (hρs : Function.support ρ ⊆ Ioo 0 1) (hρn : (∫ t, ρ t) = 1)
    {θ : ℝ} (h : 1 ≤ θ) : displacement ρ θ = 5/4 := by
  have he : (∫ t in (0:ℝ)..θ, ρ t) = ∫ t, ρ t :=
    intervalIntegral.integral_eq_integral_of_support_subset
      (fun _ ht => ⟨(hρs ht).1,(hρs ht).2.le.trans h⟩)
  rw [displacement,he,hρn,mul_one]

/-- Inflow must switch off strictly before either end of its pulse. -/
theorem inflow_support {a : ℝ × ℝ → ℝ}
    (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hρs : Function.support ρ ⊆ Ioo 0 1)
    (hρn : (∫ t, ρ t) = 1) (hs : tsupport a ⊆ Ioo 0 S ×ˢ Ioo (1/2) (3/4)) (s : ℝ) :
    tsupport (fun θ => a (s,displacement ρ θ)) ⊆ Ioo 0 1 := by
  have hsub : tsupport (fun θ => a (s,displacement ρ θ)) ⊆
      (fun θ => (s,displacement ρ θ)) ⁻¹' tsupport a :=
    closure_minimal (fun _ hz => subset_tsupport a hz)
      ((isClosed_tsupport _).preimage (continuous_const.prodMk (displacement_smooth hρ).continuous))
  intro θ hθ
  have h : displacement ρ θ ∈ Ioo (1/2 : ℝ) (3/4) := (hs (hsub hθ)).2
  constructor
  · by_contra! hn
    rw [displacement_left hρs hn] at h
    norm_num at h
  · by_contra! hn
    rw [displacement_right hρs hρn hn] at h
    norm_num at h

/-- Change variables to actual pulse time. For every interior inlet label there
is a time at which the desired retained amount has been admitted. -/
theorem timed_pulse_identity (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ)
    (hρs : Function.support ρ ⊆ Ioo 0 1) (hρn : (∫ t, ρ t) = 1)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hp : ∀ y ∈ Ioo (1 : ℝ) 2, 0 < f y)
    (hB : ContDiff ℝ (⊤ : ℕ∞) B) (hs : tsupport B ⊆ Ioo 0 S ×ˢ Ioo 1 2)
    (s : ℝ) {y : ℝ} (hy : y ∈ Ioo (1 : ℝ) 2) :
    ∃ θ ∈ Ioo (0 : ℝ) 1, displacement ρ θ = inletThreshold y ∧
      f y ^ 2 * (∫ t in (0:ℝ)..θ, pulseSignal f B (s,displacement ρ t) * (5/4 * ρ t)) =
        inletThreshold y * f y * B (s,y) := by
  have h0 := displacement_left hρs le_rfl
  have h1 := displacement_right hρs hρn le_rfl
  have hy' := inletThreshold_mem hy
  have hr : inletThreshold y ∈ Ioo (displacement ρ 0) (displacement ρ 1) := by
    rw [h0,h1]
    constructor <;> linarith [hy'.1,hy'.2]
  obtain ⟨θ,hθ,he⟩ := intermediate_value_Ioo zero_le_one
    (displacement_smooth hρ).continuous.continuousOn hr
  refine ⟨θ,hθ,he,?_⟩
  have hc : Continuous (fun x : ℝ => pulseSignal f B (s,x)) :=
    (pulseSignal_smooth hf hp hB hs).continuous.comp (continuous_const.prodMk continuous_id)
  have ht : Continuous (fun t : ℝ => 5/4 * ρ t) := continuous_const.mul hρ.continuous
  have hx := intervalIntegral.integral_comp_mul_deriv (a := (0:ℝ)) (b := θ)
    (fun t _ => displacement_derivative hρ.continuous t) ht.continuousOn hc
  simp only [Function.comp_apply, h0, he] at hx
  rw [hx]
  exact pulseSignal_integral hf hp hB hs s hy

end LocalizedBoundary
