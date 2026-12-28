module
public import SingleControl.ConeHeatPhysical

/-! # The smooth reduced load for a single passive wall signal -/

@[expose] public noncomputable section
namespace SingleControl.Cone.Passive
open Set LocalizedBoundary LocalizedBoundary.Spatial MeasureTheory Filter Topology
open scoped InnerProductSpace ContDiff
set_option maxHeartbeats 600000

variable {Ω Γ : Set Plane} {T t : ℝ} {J : ℝ → H Ω}

variable {M : Scalar Ω →L[ℝ] H Ω} {α : ℝ → ℝ} {Z : ℝ → Scalar Ω}

open SingleControl.Pulse.Cartesian (potentialMap potential_weak)
variable {Y : Plane → Plane}

open SingleControl.Pulse.Cartesian (laplace)

open SingleControl.Pulse.Cartesian (Flow)
variable {F : Flow}

variable {ζ : Plane → ℝ}

def liftLoad (Y : Plane → Plane) (α : ℝ → ℝ) (ζ : Plane → ℝ) (t : ℝ) (x : Plane) :=
  deriv α t * ζ x + -α t * laplace ζ x + (α t * α t) * fderiv ℝ ζ x (Y x)

theorem smooth_laplace (h : ContDiff ℝ ∞ ζ) : ContDiff ℝ ∞ (laplace ζ) := by
  have hd := h.fderiv_right (m := ∞) (by simp)
  have hd' := hd.fderiv_right (m := ∞) (by simp)
  exact ((hd'.clm_apply contDiff_const).clm_apply contDiff_const).add
    ((hd'.clm_apply contDiff_const).clm_apply contDiff_const)

private theorem smooth_read (h : Domain Ω Γ) (hζ : ContDiff ℝ ∞ ζ) :
    ∃ z : Scalar Ω, ⇑z =ᵐ[volume.restrict Ω] ζ ∧ ∀ k, Order Ω k z := by
  have he := Planar.WallData.read_ae h hζ.continuous
  exact ⟨_,he,fun k => (order_smooth h hζ k).congr h he.symm⟩

theorem lift_data (h : Domain Ω Γ) (T : ℝ) (hy : ContDiff ℝ ∞ Y)
    (ha : ContDiff ℝ ∞ α) (h₀ : α =ᶠ[𝓝 0] 0) (hζ : ContDiff ℝ ∞ ζ) :
    ∃ Z : ℝ → Scalar Ω, (∀ n, Flat T n Z) ∧ (∀ k, TimeOrder Ω T k Z) ∧
      ∀ t, Continuous (liftLoad Y α ζ t) ∧ ⇑(Z t) =ᵐ[volume.restrict Ω] liftLoad Y α ζ t := by
  have hd := (contDiff_infty_iff_deriv.mp ha).2
  have h₁ := smooth_laplace hζ
  have h₂ := (hζ.fderiv_right (m := ∞) (by simp)).clm_apply hy
  obtain ⟨a,ha₀,ha'⟩ := smooth_read h hζ
  obtain ⟨b,hb₀,hb'⟩ := smooth_read h h₁
  obtain ⟨c,hc₀,hc'⟩ := smooth_read h h₂
  let D := fun t => deriv α t • a
  let E := fun t => -α t • b
  let H := fun t => (α t * α t) • c
  let Z := D + E + H
  have hZ : ContDiff ℝ ∞ Z := ((hd.smul contDiff_const).add
    (ha.neg.smul contDiff_const)).add ((ha.mul ha).smul contDiff_const)
  have hz : Z =ᶠ[𝓝 0] 0 := by
    have he : deriv α =ᶠ[𝓝 0] 0 := h₀.deriv.trans (by simp)
    filter_upwards [h₀,he] with t ht he'
    simp [Z,D,E,H,ht,he']
  refine ⟨Z,Flat.of_smooth T hZ hz,?_,?_⟩
  · intro k
    exact ((time_scale_const h T hd (ha' k)).add (time_scale_const h T ha.neg (hb' k)) h).add
      (time_scale_const h T (ha.mul ha) (hc' k)) h
  · intro t
    refine ⟨((continuous_const.mul hζ.continuous).add
      (continuous_const.mul h₁.continuous)).add (continuous_const.mul h₂.continuous),?_⟩
    change ⇑(D t+E t+H t : Scalar Ω) =ᵐ[volume.restrict Ω] _
    filter_upwards [Lp.coeFn_add (D t+E t) (H t),Lp.coeFn_add (D t) (E t),
      Lp.coeFn_smul (deriv α t) a,Lp.coeFn_smul (-α t) b,Lp.coeFn_smul (α t * α t) c,
      ha₀,hb₀,hc₀] with x h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀
    simp only [h₃,Pi.add_apply,h₄,D,E,H,h₅,h₆,h₇,Pi.smul_apply,h₈,h₉,h₁₀,liftLoad,smul_eq_mul]

private theorem additive_deriv {u : Plane → ℝ} (hu : ContDiff ℝ ∞ u)
    (hζ : ContDiff ℝ ∞ ζ) (c : ℝ) :
    fderiv ℝ (fun x => u x + c * ζ x) = fderiv ℝ u + c • fderiv ℝ ζ := by
  funext x
  exact ((hu.differentiable (by simp) x).hasFDerivAt.add
    ((hζ.differentiable (by simp) x).hasFDerivAt.const_smul c)).fderiv

private theorem additive_laplace {u : Plane → ℝ} (hu : ContDiff ℝ ∞ u)
    (hζ : ContDiff ℝ ∞ ζ) (c : ℝ) (x : Plane) :
    laplace (fun y => u y + c * ζ y) x = laplace u x + c * laplace ζ x := by
  have hd := ((hu.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x).hasFDerivAt
  have hd' := ((hζ.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x).hasFDerivAt
  unfold laplace Pulse.Cartesian.Hess
  rw [additive_deriv hu hζ,(hd.add (hd'.const_smul c)).fderiv]
  simp only [add_apply,smul_apply,smul_eq_mul]
  ring

/-- Both the classical equation and its reduced time-smooth Dirichlet
trajectory are retained for each slot. -/
structure Lifted (Ω : Set Plane) (T : ℝ) (M : Scalar Ω →L[ℝ] H Ω) (Y : Plane → Plane)
    (α : ℝ → ℝ) (ζ : Plane → ℝ) where
  Z : ℝ → Scalar Ω
  data : ∀ t, ⇑(Z t) =ᵐ[volume.restrict Ω] liftLoad Y α ζ t
  p : SmoothPath T M α Z
  u : Flow
  reduced : Reduced Ω T Y α (liftLoad Y α ζ) u
  represents : ∀ t ∈ Icc 0 T, ⇑(p.u t) =ᵐ[volume.restrict Ω] u t

theorem lifted (h : Domain Ω Γ) (hT : 0 < T) (a : Field M Y)
    (ha : ContDiff ℝ ∞ α) (h₀ : α =ᶠ[𝓝 0] 0) (hζ : ContDiff ℝ ∞ ζ) :
    Nonempty (Lifted Ω T M Y α ζ) := by
  obtain ⟨Z,hZ,hreg,hf⟩ := lift_data h T a.smooth ha h₀ hζ
  obtain ⟨p⟩ := smooth_path h hT a.multiplier ha hZ
  obtain ⟨u,hu,he⟩ := p.physical h hT a ha hreg hZ (fun t _ => hf t)
  exact ⟨⟨Z,fun t => (hf t).2,p,u,hu,he⟩⟩

namespace Lifted
variable (a : Lifted Ω T M Y α ζ)

def value (t : ℝ) (x : Plane) := a.u t x + α t * ζ x

theorem joint (ha : Continuous α) (hζ : Continuous ζ) :
    ContinuousOn (Function.uncurry a.value) (Icc 0 T ×ˢ closure Ω) :=
  a.reduced.joint.add ((ha.comp continuous_fst).mul (hζ.comp continuous_snd)).continuousOn

theorem init (h₀ : α 0 = 0) {x : Plane} (hx : x ∈ closure Ω) : a.value 0 x = 0 := by
  rw [value,h₀,a.reduced.init x hx,zero_mul,add_zero]

theorem wall (ht : t ∈ Icc 0 T) {x : Plane} (hx : x ∈ frontier Ω) : a.value t x = α t * ζ x := by
  rw [value,a.reduced.wall t ht x hx,zero_add]

theorem smooth (hζ : ContDiff ℝ ∞ ζ) (ht : t ∈ Ioo 0 T) : ContDiff ℝ ∞ (a.value t) :=
  (a.reduced.smooth t ht).add (contDiff_const.mul hζ)

theorem equation (ha : ContDiff ℝ ∞ α) (hζ : ContDiff ℝ ∞ ζ)
    (ht : t ∈ Ioo 0 T) {x : Plane} (hx : x ∈ Ω) :
    HasDerivAt (fun r => a.value r x)
      (laplace (a.value t) x - α t * fderiv ℝ (a.value t) x (Y x)) t := by
  have hu := a.reduced.smooth t ht
  have hd := a.reduced.equation t ht x hx
  refine (hd.add ((ha.differentiable (by simp) t).hasDerivAt.mul_const (ζ x))).congr_deriv ?_
  unfold value liftLoad
  rw [additive_laplace hu hζ,additive_deriv hu hζ]
  simp only [Pi.add_apply,Pi.smul_apply,add_apply,
    smul_apply,smul_eq_mul]
  ring

end Lifted

end SingleControl.Cone.Passive
