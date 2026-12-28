module
public import SingleControl.PeriodicExtraFrame

/-! # Scalar curl and velocity under reversal of orientation -/

@[expose] public noncomputable section
namespace SingleControl.PeriodicExtra
open Set Filter Metric Planar.Interior Planar.Interior.TwoDisk
open Planar.Interior.Shifts (disk mem_disk)
open FlowAnalysis.PhysicalStress (divergence)
open FlowAnalysis.GlobalVectorCalculus (planarCurl planarCurl_contDiff)
open scoped ContDiff Topology ComplexConjugate
local notation "P" => ℝ × ℝ
variable {z y : P} {m n : ℂ} {b R L r κ η D : ℝ} {u A M C : P → P}


local notation "σ" => Complex.conjLIE

theorem mirror (x : P) : axes σ x = (x.1,-x.2) := by
  simp [axes_apply,Complex.equivRealProdCLM_apply,Complex.equivRealProdCLM_symm_apply]

theorem mirror_cancel (x : P) : axes σ (axes σ x) = x := by simp [mirror]

theorem mirror_derivatives (hu : ContDiff ℝ ∞ u) (x : P) :
    divergence (push σ u) x = divergence u (axes σ x) ∧
    planarCurl (push σ u) x = -planarCurl u (axes σ x) := by
  let D := fderiv ℝ u (axes σ x)
  have hv := (hu.differentiable (by simp) (axes σ x)).hasFDerivAt
  have hr : HasFDerivAt (push σ u) ((axes σ).toContinuousLinearMap.comp (D.comp (axes σ).toContinuousLinearMap)) x :=
    (axes σ).toContinuousLinearMap.hasFDerivAt.comp x (hv.comp x ((axes σ).toContinuousLinearMap.hasFDerivAt))
  rw [(div_curl hr).1,(div_curl hr).2,(div_curl hv).1,(div_curl hv).2]
  have hf : axes σ (1,0) = (1,0) := by simp [mirror]
  have hg : axes σ (0,1) = -((0,1) : P) := by simp [mirror]
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,hf,hg,map_neg,D]
  simp only [mirror,Prod.fst_neg,Prod.snd_neg]
  constructor <;> ring

theorem mirror_steady (hu : ContDiff ℝ ∞ u) (hs : Steady u) : Steady (push σ u) := by
  have h : planarCurl (push σ u) = -(planarCurl u ∘ axes σ) :=
    funext fun x => (mirror_derivatives hu x).2
  funext x
  rw [conv,h,fderiv_neg,fderiv_comp x ((planarCurl_contDiff hu).differentiable (by simp) _)
    (axes σ).differentiableAt,(axes σ).hasFDerivAt.fderiv,neg_apply,
    ContinuousLinearMap.comp_apply,push,Complex.conjLIE_symm,
    ContinuousLinearEquiv.coe_coe,mirror_cancel]
  change -conv u (axes σ x) = _
  rw [hs,Pi.zero_apply,neg_zero,Pi.zero_apply]

theorem mirror_core (hu : Core u m r κ) (hr : 0 < r) :
    Core (push σ u) (σ m) r (-κ) := by
  intro x hx
  rw [← axes_center] at hx ⊢
  obtain ⟨y,rfl⟩ := (axes σ).surjective x
  rw [push_at,hu ((axes_disk σ hr).mp hx),map_smul]
  simp [mirror,Passage.J]
  constructor <;> ring

end SingleControl.PeriodicExtra
