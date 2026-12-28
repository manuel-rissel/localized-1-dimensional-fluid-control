module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.SmoothReturn.Average

/-! # The smooth integral operator in the local inversion formula -/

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

def translate (dom : Domain Ω Γ) (h : Weight ρ) (x : Plane) : Scalar Ω :=
  value dom (p := fun y => ρ (y-x))
    (h.smooth.continuous.comp (continuous_id.sub continuous_const))

theorem translate_smooth (dom : Domain Ω Γ) (h : Weight ρ) : ContDiff ℝ ∞ (translate dom h) :=
  smooth_value dom (f := fun p : Plane × Plane => ρ (p.2-p.1))
    (h.smooth.comp (contDiff_snd.sub contDiff_fst))

def read (dom : Domain Ω Γ) (i : Fin 2) : Scalar Ω →L[ℝ] Scalar Ω :=
  (component Ω i).comp ((val Ω).comp (reconstruction dom.curl_bijective).toContinuousLinearMap)

/-- The first part of the local inversion formula uses only the H¹
reconstruction and a smooth test. -/
def meanOp (dom : Domain Ω Γ) (h : Weight ρ) (x : Plane) : Scalar Ω →L[ℝ] Plane :=
  let b := innerSL ℝ (translate dom h x)
  (b.comp (read dom 0)).prod (b.comp (read dom 1))

theorem mean_smooth (dom : Domain Ω Γ) (h : Weight ρ) :
    ContDiff ℝ ∞ (meanOp dom h) := by
  have hb := (innerSL ℝ (E := Scalar Ω)).contDiff.comp (translate_smooth dom h)
  let P : ((Scalar Ω →L[ℝ] ℝ) × (Scalar Ω →L[ℝ] ℝ)) ≃ₗᵢ[ℝ] (Scalar Ω →L[ℝ] Plane) :=
    ContinuousLinearMap.prodₗᵢ ℝ
  exact P.contDiff.comp ((hb.clm_comp (contDiff_const (c := read dom 0))).prodMk
    (hb.clm_comp (contDiff_const (c := read dom 1))))

theorem mean_eq (dom : Domain Ω Γ) (h : Weight ρ) {w : Scalar Ω}
    (hu : ContDiff ℝ ∞ u)
    (hw : ⇑(val Ω (reconstruction dom.curl_bijective w)) =ᵐ[μΩ] vectorEquiv ∘ u)
    (x : Plane) : meanOp dom h x w = ∫ y in Ω, ρ (y-x) • u y := by
  have hint : IntegrableOn (fun y => ρ (y-x) • u y) Ω :=
    (((h.smooth.continuous.comp (continuous_id.sub continuous_const)).smul
      hu.continuous).continuousOn.integrableOn_compact
        dom.bounded.isCompact_closure).mono_set subset_closure
  have ht : ⇑(translate dom h x) =ᵐ[μΩ] fun y => ρ (y-x) := value_ae dom _
  have hc (i : Fin 2) : ⇑(read dom i w) =ᵐ[μΩ] fun y => vectorEquiv (u y) i := by
    filter_upwards [component_ae Ω i (val Ω (reconstruction dom.curl_bijective w)),hw]
      with y hc hy using hc.trans (congrArg (fun v : Vec => v i) hy)
  change (⟪translate dom h x,read dom 0 w⟫_ℝ,⟪translate dom h x,read dom 1 w⟫_ℝ) = _
  apply Prod.ext
  · dsimp only
    rw [fst_integral hint,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [ht,hc 0] with y hy hi
    rw [hy,hi,Real.inner_apply]
    simp [vectorEquiv_apply,vector]
  · dsimp only
    rw [snd_integral hint,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [ht,hc 1] with y hy hi
    rw [hy,hi,Real.inner_apply]
    simp [vectorEquiv_apply,vector]

end Planar.Interior.SmoothReturn
