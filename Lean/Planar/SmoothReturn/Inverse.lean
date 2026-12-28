module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.SmoothReturn.Mean

/-! # A smooth local formula for the inverse curl operator -/

@[expose] public noncomputable section
namespace Planar.Interior.SmoothReturn
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane}
set_option maxHeartbeats 1500000

open Passage Shifts
open FlowAnalysis.Cutoff (seedCoefficient seedCoefficient_contDiff seedCoefficient_pos
  seedCoefficient_nonneg seedCoefficient_zero)
local notation "μΩ" => volume.restrict Ω
variable {r t s S : ℝ} {x y z : Plane} {ρ g f : Plane → ℝ} {u v : Plane → Plane}
  {D A B : Set Plane} {dom : Domain Ω Γ}

variable {w ξ : ℝ → Plane → ℝ} {U : ℝ → Plane → Plane}
  {n : ℕ} {a b C : ℝ}

def inverse (dom : Domain Ω Γ) (h : Weight ρ) (hf : Continuous f) : Plane → Plane :=
  (fun x => meanOp dom h x (value dom hf)) - correction ρ f

theorem smooth_twist (h : Weight ρ) (hw : ContDiff ℝ ∞ (Function.uncurry w)) :
    ContDiff ℝ ∞ (fun p : (ℝ × Plane) × ℝ => twist ρ (w p.1.1) p.1.2 p.2) := by
  let H (p : ((ℝ × Plane) × ℝ) × Plane) :=
    ρ p.2 • w p.1.1.1 (p.1.1.2+p.1.2 • p.2) • J p.2
  have hs : ContDiff ℝ ∞ H :=
    (h.smooth.comp contDiff_snd).smul
      ((hw.comp (((contDiff_fst.fst).fst).prodMk
        ((contDiff_fst.fst.snd).add (contDiff_fst.snd.smul contDiff_snd)))).smul
        (J.contDiff.comp contDiff_snd))
  exact smooth_integral h.compact hs

theorem twist_smooth (h : Weight ρ) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (Function.uncurry (twist ρ f)) :=
  (smooth_twist (w := fun _ => f) h (hf.comp contDiff_snd)).comp
    ((contDiff_const (c := (0:ℝ)) |>.prodMk contDiff_fst).prodMk contDiff_snd)

theorem correction_smooth (h : Weight ρ) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (correction ρ f) := smooth_integral isCompact_Icc (twist_smooth h hf)

theorem smooth_inverse (dom : Domain Ω Γ) (h : Weight ρ)
    (hw : ContDiff ℝ ∞ (Function.uncurry w)) :
    ContDiff ℝ ∞ (fun p : ℝ × Plane => inverse dom h (smooth_slice hw p.1).continuous p.2) :=
  ((mean_smooth dom h).comp contDiff_snd |>.clm_apply
    ((smooth_value dom hw).comp contDiff_fst)).sub
      (smooth_integral isCompact_Icc (smooth_twist h hw))

theorem inverse_smooth (dom : Domain Ω Γ) (h : Weight ρ) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (inverse dom h hf.continuous) :=
  ((mean_smooth dom h).clm_apply contDiff_const).sub (correction_smooth h hf)

theorem inverse_eq (dom : Domain Ω Γ) (h : Weight ρ) (hf : ContDiff ℝ ∞ f)
    (hu : ContDiff ℝ ∞ u) (hs : Solves Ω u f)
    (hw : ⇑(val Ω (reconstruction dom.curl_bijective (value dom hf.continuous))) =ᵐ[μΩ]
      vectorEquiv ∘ u) (hi : Inside Ω ρ x) : inverse dom h hf.continuous x = u x := by
  rw [inverse,Pi.sub_apply,mean_eq dom h hu hw]
  exact (average_identity h hu hf hs hi).symm

/-- Pointwise identification on the interior region for a smooth load. -/
theorem inverse_velocity (dom : Domain Ω Γ) (h : Weight ρ) (hf : ContDiff ℝ ∞ f) :
    ∃ u : Plane → Plane,
      (fun x => vectorEquiv.symm (val Ω (reconstruction dom.curl_bijective
        (value dom hf.continuous)) x)) =ᵐ[μΩ] u ∧
      ∀ x, Inside Ω ρ x → inverse dom h hf.continuous x = u x := by
  obtain ⟨p,hp,_,hl,he⟩ := dom.smooth_stream hf (value_ae dom hf.continuous)
  have hv : (fun x => vectorEquiv.symm (val Ω (reconstruction dom.curl_bijective
      (value dom hf.continuous)) x)) =ᵐ[μΩ] Extension.field p := by
    filter_upwards [he] with x hx
    rw [hx,Function.comp_apply,SmoothTrace.field_eq]
  refine ⟨_,hv,fun x => inverse_eq dom h hf (Extension.field_smooth hp) ?_ ?_⟩
  · exact fun y hy => AngularExample.differential hp y (hl _ hy)
  · filter_upwards [hv] with y hy
    rw [Function.comp_apply,← hy,ContinuousLinearEquiv.apply_symm_apply]

end Planar.Interior.SmoothReturn
