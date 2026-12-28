module
public import SingleControl.ForceFloorCompact

/-! # Normalized compact vorticity in an arbitrary interior open set -/

@[expose] public noncomputable section
namespace SingleControl.ForceFloor
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace

variable {Ω Γ : Set Plane} {ν T : ℝ}

open scoped ContDiff
local notation "μ" => volume.restrict Ω

theorem grad_ne (dom : Domain Ω Γ) {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f)
    (hk : HasCompactSupport f) (hs : tsupport f ⊆ Ω) (hn : f ≠ 0) :
    gradTest Ω f hf hk ≠ 0 := by
  have h₂ : MemLp f 2 μ := hf.continuous.memLp_of_hasCompactSupport hk
  have hr : Represents (h₂.toLp f) f := ⟨hf,hk,hs,h₂.coeFn_toLp.symm⟩
  let v : TestSpace Ω := ⟨h₂.toLp f, f, hr⟩
  have he : representative Ω v = f := (representative_represents v).unique hr
  have hv : testGrad Ω v = gradTest Ω f hf hk := by
    apply Lp.ext
    exact (gradTest_ae Ω _ (representative_represents v).1 (representative_represents v).2.1).trans
      ((congrArg gradient he).eventuallyEq.trans (gradTest_ae Ω f hf hk).symm)
  intro h
  obtain ⟨C,_,hc⟩ := test_poincare dom.isOpen dom.bounded
  have hx := hc v
  rw [hv,h,norm_zero,mul_zero] at hx
  have hx' := norm_eq_zero.mp (le_antisymm hx (norm_nonneg _))
  have hr' : Represents v.val f := hr
  rw [hx'] at hr'
  exact hn (hr'.unique ⟨contDiff_const,HasCompactSupport.zero,by simp,(Lp.coeFn_zero _ _ _).symm⟩)

theorem mode (dom : Domain Ω Γ) {U : Set Plane} (ho : IsOpen U) (hn : U.Nonempty)
    (hs : U ⊆ Ω) :
    ∃ w : X Ω, ‖curl Ω w‖ = 1 ∧ ‖w‖^2 = ‖val Ω w‖^2 + 1 ∧
      ∀ᵐ x ∂μ, x ∉ U → curl Ω w x = 0 := by
  obtain ⟨z,hz⟩ := hn
  obtain ⟨f,hf,hk,hd,_,he⟩ := exists_contDiff_tsupport_subset (n := ⊤) (ho.mem_nhds hz)
  let u := turn ∘ gradient f
  have hu : ContDiff ℝ ∞ u := turn.contDiff.comp (smooth_gradient hd)
  have hku : HasCompactSupport u := (compact_gradient hk).comp_left (map_zero turn)
  have hsu : tsupport u ⊆ U := by
    refine (tsupport_comp_subset (map_zero turn) _).trans ?_
    change tsupport (gradMap ∘ fderiv ℝ f) ⊆ U
    exact (tsupport_comp_subset (map_zero gradMap) _).trans ((tsupport_fderiv_subset ℝ).trans hf)
  obtain ⟨j,hj,hg⟩ := dom.smooth_jet hu
  have hv : j.val 0 = turnField Ω (gradTest Ω f hd hk) := by
    apply Lp.ext
    filter_upwards [hj,turnField_ae (gradTest Ω f hd hk),gradTest_ae Ω f hd hk] with x hx hy hz
    rw [hx,hy,hz]
    rfl
  have ha : j.val 0 ∈ Solenoidal Ω := hv.symm ▸ tangent hd hk (hf.trans hs)
  let w : X Ω := ⟨j.val,j.property,ha⟩
  have hnorm := compact_norm hu hku (hsu.trans hs) (divergence_turn_gradient hd) w hg
  have hn : curl Ω w ≠ 0 := by
    intro h
    have heq : w = 0 := dom.curl_bijective.1 (h.trans (map_zero _).symm)
    have hw : j.val 0 = 0 := (congrArg (val Ω) heq).trans (map_zero _)
    rw [hv] at hw
    have hzero := congrArg norm hw
    rw [turnField_norm,norm_zero,norm_eq_zero] at hzero
    exact grad_ne dom hd hk (hf.trans hs) (fun hz => by simp [hz] at he) hzero
  have hp := norm_pos_iff.mpr hn
  let c := ‖curl Ω w‖⁻¹
  have hc : ‖c‖*‖curl Ω w‖ = 1 := by
    rw [Real.norm_of_nonneg (show 0 ≤ c from by unfold c; positivity)]
    exact inv_mul_cancel₀ hp.ne'
  refine ⟨c • w, by rw [map_smul,norm_smul,hc], ?_, ?_⟩
  · rw [map_smul,norm_smul,norm_smul,mul_pow,mul_pow,hnorm,mul_add,← mul_pow ‖c‖ ‖curl Ω w‖,hc,one_pow]
  · rw [map_smul]
    have hcurl : ∀ᵐ x ∂μ, curl Ω w x = j.val 1 x 1 - j.val 2 x 0 := curlJet_ae Ω j.val
    filter_upwards [hcurl,hg 0,hg 1,Lp.coeFn_smul c (curl Ω w)] with x hx h₀ h₁ hc
    intro hxU
    have hd : fderiv ℝ u x = 0 := image_eq_zero_of_notMem_tsupport
      (fun h => hxU (hsu (tsupport_fderiv_subset ℝ h)))
    change j.val 1 x = _ at h₀
    change j.val 2 x = _ at h₁
    rw [hc,Pi.smul_apply,hx,h₀,h₁,hd]
    simp

end SingleControl.ForceFloor
