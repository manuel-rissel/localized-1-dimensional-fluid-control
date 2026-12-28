module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.SmoothReturn.Radial

/-! # Recovering the directional derivative of a solenoidal field by radial averaging -/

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

local notation "e₁" => ((1,0) : Plane)
local notation "e₂" => ((0,1) : Plane)

/-- A radial average annihilates derivatives along circles. -/
theorem rotation_zero (h : Weight ρ) (hv : ContDiff ℝ ∞ v) :
    (∫ z, ρ z • fderiv ℝ v z (J z)) = 0 := by
  let L (z : Plane) := ρ z • ((-z.2) • v z)
  let R (z : Plane) := ρ z • (z.1 • v z)
  have hl : ContDiff ℝ ∞ L := h.smooth.smul (contDiff_snd.neg.smul hv)
  have hr : ContDiff ℝ ∞ R := h.smooth.smul (contDiff_fst.smul hv)
  have h₁ := partial_zero hl (h.compact.smul_right (f' := fun z => -z.2 • v z)) e₁
  have h₂ := partial_zero hr (h.compact.smul_right (f' := fun z => z.1 • v z)) e₂
  rw [show (0:Plane) = (∫ z, fderiv ℝ L z e₁) + (∫ z, fderiv ℝ R z e₂) from by
    rw [h₁.2,h₂.2,zero_add],← integral_add h₁.1 h₂.1]
  apply integral_congr_ae
  filter_upwards with z
  have hd := (h.smooth.differentiable (by simp) z).hasFDerivAt
  have hu := (hv.differentiable (by simp) z).hasFDerivAt
  have hL : HasFDerivAt L _ z :=
    hd.smul ((hasFDerivAt_snd (𝕜 := ℝ) (p := z)).neg.smul hu)
  have hR : HasFDerivAt R _ z :=
    hd.smul ((hasFDerivAt_fst (𝕜 := ℝ) (p := z)).smul hu)
  have he : J z = -z.2 • e₁ + z.1 • e₂ := by simp [J_eq,Prod.smul_mk]
  have hz := h.radial z
  rw [he,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at hz
  rw [hL.fderiv,hR.fderiv,he,map_add,map_smul,map_smul]
  ext <;> simp
  · linear_combination - (v z).1 * hz
  · linear_combination - (v z).2 * hz

theorem divcurl_matrix (D : Plane →L[ℝ] Plane) (hd : (D e₁).1 + (D e₂).2 = 0)
    (z : Plane) :
    D z = ((D e₁).2 - (D e₂).1) • J z + J (D (J z)) := by
  have he : ∀ y : Plane, D y = y.1 • D e₁ + y.2 • D e₂ :=
    fun y => FlowAnalysis.PhysicalStress.clm_apply_coordinates D y
  rw [he z,he (J z)]
  ext <;> simp [J_eq]
  · linear_combination z.1 * hd
  · linear_combination z.2 * hd

theorem angular_average (h : Weight ρ) (hu : ContDiff ℝ ∞ u)
    (x : Plane) (ht : 0 < t) :
    (∫ z, ρ z • J (fderiv ℝ u (x + t • z) (J z))) = 0 := by
  let v (z : Plane) := J (u (x + t • z))
  have hv : ContDiff ℝ ∞ v :=
    J.contDiff.comp (hu.comp (contDiff_const.add (contDiff_id.const_smul t)))
  refine (smul_eq_zero.mp (show t • (∫ z, ρ z • J (fderiv ℝ u (x + t • z) (J z))) = 0
    from ?_)).resolve_left ht.ne'
  rw [← integral_smul]
  refine Eq.trans ?_ (rotation_zero h hv)
  apply integral_congr_ae
  filter_upwards with z
  have he : HasFDerivAt (fun w => x + t • w) _ z :=
    ((hasFDerivAt_id (𝕜 := ℝ) z).const_smul t).const_add x
  have hd : HasFDerivAt v _ z := J.hasFDerivAt.comp z
    ((hu.differentiable (by simp) _).hasFDerivAt.comp z he)
  rw [hd.fderiv]
  change t • (ρ z • _) = ρ z • J (fderiv ℝ u (x+t • z) (t • J z))
  rw [map_smul,map_smul,smul_comm t]

end Planar.Interior.SmoothReturn
