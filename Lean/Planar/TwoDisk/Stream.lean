module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.TwoDisk.Translates
public import Planar.WallEvolution.Local
public import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
public import Mathlib.Analysis.Normed.Module.Connected

/-! # Stream functions of compactly supported solenoidal fields -/

@[expose] public noncomputable section
namespace Planar.Interior.TwoDisk
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane}
set_option maxHeartbeats 1500000

open Shifts Moments Metric
open FlowAnalysis.PhysicalStress (divergence clm_apply_coordinates)
open FlowAnalysis.GlobalVectorCalculus (planarCurl)
variable {u v : Plane → Plane} {f g : Plane → ℝ} {c p z : Plane} {r b ρ R L : ℝ}
local notation "χ" => Complex.equivRealProdCLM
local notation "e₁" => ((1,0) : Plane)
local notation "e₂" => ((0,1) : Plane)

/-- The closed one-form obtained by turning a solenoidal field. -/
def form (u : Plane → Plane) (x : Plane) : Plane →L[ℝ] ℝ :=
  (u x).2 • ContinuousLinearMap.fst ℝ ℝ ℝ - (u x).1 • ContinuousLinearMap.snd ℝ ℝ ℝ

theorem symmetric (hu : ContDiff ℝ ∞ u) (hd : ∀ x, divergence u x = 0)
    (a x y : Plane) : fderiv ℝ (form u) a x y = fderiv ℝ (form u) a y x := by
  have h₁ := hu.fst.differentiable (by simp) a
  have h₂ := hu.snd.differentiable (by simp) a
  have he := hd a
  change fderiv ℝ (fun p => (u p).1) a e₁ + fderiv ℝ (fun p => (u p).2) a e₂ = 0 at he
  have he' := eq_neg_of_add_eq_zero_right he
  let A := ContinuousLinearMap.fst ℝ ℝ ℝ
  let B := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hf : fderiv ℝ (form u) a =
      (fderiv ℝ (fun p => (u p).2) a).smulRight A -
      (fderiv ℝ (fun p => (u p).1) a).smulRight B := by
    rw [show form u = (fun p => (u p).2 • A) - fun p => (u p).1 • B from rfl,
      fderiv_sub (h₂.smul_const A) (h₁.smul_const B),fderiv_smul_const h₂,fderiv_smul_const h₁]
  rw [clm_apply_coordinates (fderiv ℝ (form u) a) x,
    clm_apply_coordinates (fderiv ℝ (form u) a) y,hf]
  simp [A,B,he']
  ring

theorem primitive (hu : ContDiff ℝ ∞ u) (hd : ∀ x, divergence u x = 0) :
    ∃ q : Plane → ℝ, ContDiff ℝ ∞ q ∧ fderiv ℝ q = form u ∧ Extension.field q = u := by
  have hs : ContDiff ℝ ∞ (form u) :=
    (hu.snd.smul contDiff_const).sub (hu.fst.smul contDiff_const)
  obtain ⟨q,hq⟩ := (convex_univ (𝕜 := ℝ)).exists_forall_hasFDerivAt_of_fderiv_symmetric
    isOpen_univ (hs.differentiable (by simp)).differentiableOn (fun a _ => symmetric hu hd a)
  have he : fderiv ℝ q = form u := funext fun x => (hq x (mem_univ _)).fderiv
  refine ⟨q,contDiff_infty_iff_fderiv.mpr
    ⟨fun x => (hq x (mem_univ _)).differentiableAt, by rwa [he]⟩,he,?_⟩
  funext x
  simp [Extension.field,he,form]

/-- A uniform margin between a compact set and the edge of a disk. -/
theorem shrink {K : Set Plane} (hr : 0 < r) (hc : IsCompact K) (hs : K ⊆ disk c r) :
    ∃ b : ℝ, 0 < b ∧ b < r ∧ K ⊆ disk c b := by
  rcases K.eq_empty_or_nonempty with h|h
  · exact ⟨r/2,half_pos hr,half_lt_self hr,by simp [h]⟩
  obtain ⟨p,hp,he⟩ := hc.exists_isMaxOn h
    ((χ).symm.continuous.dist (continuous_const (y := (χ).symm c))).continuousOn
  obtain ⟨b,hb,hrb⟩ := exists_between ((mem_disk hr).mp (hs hp))
  have h0 := dist_nonneg.trans_lt hb
  exact ⟨b,h0,hrb,fun x hx => (mem_disk h0).mpr ((he hx).trans_lt hb)⟩

/-- The open exterior of a Euclidean disk is connected. -/
theorem exterior (c : Plane) (hb : 0 < b) :
    IsPreconnected {x | b < dist ((χ).symm x) ((χ).symm c)} := by
  let A := sphere (0:ℂ) 1 ×ˢ Ioi b
  have hp : IsPreconnected A := (isPreconnected_sphere
    (by rw [Complex.rank_real_complex]; norm_num : 1 < Module.rank ℝ ℂ) _ _).prod isPreconnected_Ioi
  let P : ℂ × ℝ → Plane := fun t => χ (t.2 • t.1) + c
  have hc : Continuous P :=
    ((χ).continuous.comp (continuous_snd.smul continuous_fst)).add continuous_const
  have he : P '' A = {x | b < dist ((χ).symm x) ((χ).symm c)} := by
    ext x
    constructor
    · rintro ⟨⟨v,r⟩,⟨hv,hr⟩,rfl⟩
      have h : ‖v‖ = 1 := by simpa [mem_sphere] using hv
      have hr' : b < r := hr
      change b < dist ((χ).symm (χ (r • v) + c)) ((χ).symm c)
      rw [map_add,ContinuousLinearEquiv.symm_apply_apply,dist_eq_norm,add_sub_cancel_right,
        norm_smul,h,mul_one,Real.norm_eq_abs,abs_of_pos (hb.trans hr')]
      exact hr'
    · intro hx
      let v := (χ).symm (x-c)
      have hv : b < ‖v‖ := by simpa [v,dist_eq_norm] using hx
      have h := hb.trans hv
      refine ⟨(‖v‖⁻¹ • v,‖v‖),⟨?_,hv⟩,?_⟩
      · change ‖v‖⁻¹ • v ∈ sphere (0:ℂ) 1
        rw [mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr h),
          inv_mul_cancel₀ h.ne']
      change χ (‖v‖ • ‖v‖⁻¹ • v) + c = x
      rw [smul_inv_smul₀ h.ne',show χ v = x-c from (χ).apply_symm_apply _,sub_add_cancel]
  exact he ▸ hp.image _ hc.continuousOn

/-- The gradient determines a stream up to a constant. Normalize it
on the exterior, leaving its support strictly inside the same disk. -/
theorem stream (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u)
    (hd : ∀ x, divergence u x = 0) (hr : 0 < r) (hs : tsupport u ⊆ disk c r) :
    ∃ f : Plane → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
      tsupport f ⊆ disk c r ∧ Extension.field f = u := by
  obtain ⟨q,hq,hq',hfg⟩ := primitive hu hd
  obtain ⟨b,hb,hbr,hb'⟩ := shrink hr hc hs
  let O := {x | b < dist ((χ).symm x) ((χ).symm c)}
  have ho : IsOpen O := isOpen_lt continuous_const ((χ).symm.continuous.dist continuous_const)
  have h0 : EqOn (fderiv ℝ q) 0 O := by
    intro x hx
    have h : x ∉ tsupport u := fun h => (not_lt.mpr (le_of_lt hx)) ((mem_disk hb).mp (hb' h))
    simp [hq',form,image_eq_zero_of_notMem_tsupport h]
  obtain ⟨a,ha⟩ := ho.exists_is_const_of_fderiv_eq_zero (exterior c hb)
    (hq.differentiable (by simp)).differentiableOn h0
  let f := fun x => q x - a
  have hf : tsupport f ⊆ Oᶜ := closure_minimal
    (fun x hx h => hx (sub_eq_zero.mpr (ha x h))) ho.isClosed_compl
  have hs' : tsupport f ⊆ disk c r := fun x hx =>
    (mem_disk hr).mpr (lt_of_le_of_lt (le_of_not_gt (hf hx)) hbr)
  have hc' : HasCompactSupport f := by
    apply (((isCompact_closedBall ((χ).symm c) b).image (χ).continuous).of_isClosed_subset
      (isClosed_tsupport _))
    intro x hx
    exact ⟨(χ).symm x,mem_closedBall.mpr (le_of_not_gt (hf hx)),(χ).apply_symm_apply _⟩
  refine ⟨f,hq.sub contDiff_const,hc',hs',?_⟩
  rw [← hfg]
  funext x
  simp only [Extension.field,f,fderiv_sub_const]

end Planar.Interior.TwoDisk
