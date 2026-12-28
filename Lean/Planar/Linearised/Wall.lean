module

public import Planar.Linearised.Pullback
public import Planar.WallData.Continuity
public import Boundary.SmoothCutoff

/-! # The L² nonlocal perturbation on a bounded domain

The function q is the curl of the reference velocity Y. Only continuity
of its spatial gradient in time and space enters the operator estimate.
-/
@[expose] public noncomputable section
namespace Planar.Linearised.Wall
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open Planar.WallData
open scoped Topology ContDiff InnerProductSpace
variable {S : ℝ} {Ω Γ : Set Plane} (dom : Domain Ω Γ)
local notation "I" => Time S
local notation "μΩ" => volume.restrict Ω
set_option maxHeartbeats 1500000

def multiplier : C(Planar.WallData.region dom,Vec) →L[ℝ] (H Ω →L[ℝ] Scalar Ω) :=
  ((innerSL ℝ : Vec →L[ℝ] Vec →L[ℝ] ℝ).holderL μΩ ⊤ 2 2).comp (sample dom ⊤)

theorem multiplier_ae (f : Plane → Vec) (hf : Continuous f) (v : H Ω) :
    ⇑(multiplier dom (restrictTo dom hf) v) =ᵐ[μΩ] fun x => ⟪f x,v x⟫_ℝ := by
  let L : Vec →L[ℝ] Vec →L[ℝ] ℝ := innerSL ℝ
  let g := restrictTo dom hf
  filter_upwards [L.coeFn_holder (r := 2) (sample dom ⊤ g) v,
    sample_ae dom ⊤ g,ae_restrict_mem dom.isOpen.measurableSet] with x hx he ho
  exact hx.trans (by rw [he ho]; rfl)

variable (q : Time S → Plane → ℝ)
  (hq : Continuous (fun z : Time S × Plane => gradient (q z.1) z.2))

/-- The actual reconstruction K occurs inside the multiplier. -/
def coefficient (t : I) : Scalar Ω →L[ℝ] Scalar Ω :=
  (multiplier dom (restrictTo dom (show Continuous (gradient (q t)) from
    hq.comp (continuous_const.prodMk continuous_id)))).comp (curlVelocity dom)

theorem coefficient_continuous : Continuous (coefficient dom q hq) := by
  have h (t : I) : Continuous (gradient (q t)) :=
    hq.comp (continuous_const.prodMk continuous_id)
  exact ((multiplier dom).continuous.comp (joint_restrict dom h hq)).clm_comp continuous_const

include hq in
theorem exists_perturbation :
    ∃ N : Perturbation S (Scalar Ω), ∀ t : I, ∀ w : Scalar Ω,
      ⇑(N.op t w) =ᵐ[μΩ] fun x => ⟪gradient (q t) x,curlVelocity dom w x⟫_ℝ := by
  have hc := coefficient_continuous dom q hq
  obtain ⟨M,hM⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  let N : Perturbation S (Scalar Ω) := {
    op := coefficient dom q hq
    strong := (hc.comp continuous_fst).clm_apply continuous_snd
    bound := |M|
    nonneg := abs_nonneg _
    estimate t := (hM t (mem_univ _)).trans (le_abs_self _) }
  refine ⟨N,fun t w => ?_⟩
  exact multiplier_ae dom (gradient (q t))
    (hq.comp (continuous_const.prodMk continuous_id)) (curlVelocity dom w)

theorem perturbation_zero {q : Plane → ℝ} (hs : ContDiff ℝ ∞ q)
    {v w : Scalar Ω} (hv : ⇑v =ᵐ[μΩ] fun x => ⟪gradient q x,curlVelocity dom w x⟫_ℝ) :
    (∫ x in Ω, v x) = 0 :=
  by
    obtain ⟨p,hp,hk,_,he,_⟩ := smooth_restriction dom.bounded.isCompact_closure
      isOpen_univ (subset_univ _) hs.contDiffOn
    refine Eq.trans (integral_congr_ae ?_) ((mem_solenoidal_iff Ω _).mp
      (val_mem Ω (reconstruction dom.curl_bijective w)) p hp hk)
    filter_upwards [hv,ae_restrict_mem dom.isOpen.measurableSet] with x hx ho
    have hg : p =ᶠ[𝓝 x] q :=
      Filter.mem_of_superset (dom.isOpen.mem_nhds ho) (fun y hy => he (subset_closure hy))
    simp only [hx,Spatial.gradient,hg.fderiv_eq]
    rfl

end Planar.Linearised.Wall
