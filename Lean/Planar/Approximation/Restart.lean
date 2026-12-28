module

public import Planar.WallData.Endpoint
public import Planar.FreeControl.Bounded

/-! # Restarting the physical vorticity equation after the controls vanish -/

@[expose] public noncomputable section
namespace Planar.Approximation.Bounded
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar.WallData Planar.FreeControl
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane} {dom : Domain Ω Γ} {ν T d : ℝ} {F J : ℝ → H Ω}
  {N φ : ℝ → Plane → ℝ} {z₀ : Scalar Ω} {z : ℝ → Scalar Ω}
  {W : ℝ → H Ω} {u : ℝ → H1 Ω}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)
set_option maxHeartbeats 1500000

theorem restrict_solution (h : WallData.Solution dom ν T F N φ z₀ z W u) (hd : d ≤ T) :
    WallData.Solution dom ν d F N φ z₀ z W u := by
  have hs : Icc (0:ℝ) d ⊆ Icc 0 T := Icc_subset_Icc_right hd
  obtain ⟨B,hB,hb,he⟩ := h.transport
  exact ⟨h.initial,h.continuous.mono hs,h.velocity.mono hs,
    h.dissipation.mono_measure (Measure.restrict_mono_set _ hs),
    fun t ht => h.curl t (hs ht),fun t ht => h.normal t (hs ht),
    ae_restrict_of_ae_restrict_of_subset hs h.trace,B,
    ae_restrict_of_ae_restrict_of_subset hs hB,hb.mono_measure (Measure.restrict_mono_set _ hs),
    fun q t ht => he q t (hs ht)⟩

theorem restart_flux (h : WeakFlux T z J) (hJ : MemLp J 2 τ) (hd : d ∈ Icc 0 T) :
    WeakFlux (T-d) (fun t => z (d+t)) (fun t => J (d+t)) := by
  intro q t ht
  have hm : d+t ∈ Icc 0 T := ⟨add_nonneg hd.1 ht.1,by linarith [ht.2]⟩
  have hi : IntegrableOn J (Icc 0 T) := hJ.integrable (by norm_num)
  have ha := (intervalIntegrable_iff_integrableOn_Icc_of_le hd.1).mpr
    (hi.mono_set (Icc_subset_Icc_right hd.2))
  have hb := (intervalIntegrable_iff_integrableOn_Icc_of_le (le_add_of_nonneg_right ht.1)).mpr
    (hi.mono_set (Icc_subset_Icc hd.1 hm.2))
  dsimp only
  rw [add_zero,intervalIntegral.integral_comp_add_left,add_zero,
    show z (d+t)-z d = (z (d+t)-z 0)-(z d-z 0) by abel,
    inner_sub_right,h q _ hm,h q _ hd,
    ← intervalIntegral.integral_add_adjacent_intervals ha hb,inner_add_right,add_sub_cancel_left]

/-- Translation preserves the original force on the tail. The weak
identity at the switch is subtracted before the change of variable. -/
theorem free_tail (h : WallData.Solution dom ν T F N φ z₀ z W u) (hd : d ∈ Icc 0 T)
    (hj : ∀ t ∈ Icc d T, F t = J (t-d))
    (hn : ∀ t ∈ Icc d T, N t = 0) (hp : ∀ t ∈ Icc d T, φ t = 0) :
    WallData.Solution dom ν (T-d) J 0 0 (z d)
      (fun r => z (d+r)) (fun r => W (d+r)) (fun r => u (d+r)) := by
  have hm : MapsTo (fun r => d+r) (Icc 0 (T-d)) (Icc d T) :=
    fun r hr => ⟨le_add_of_nonneg_right hr.1,by linarith [hr.2]⟩
  have hs : Icc d T ⊆ Icc 0 T := Icc_subset_Icc_left hd.1
  have hm' : MapsTo (fun r => d+r) (Icc 0 (T-d)) (Icc 0 T) := fun _ hr => hs (hm hr)
  have hμ := (EnergyVelocity.restart_measure d T).quasiMeasurePreserving
  obtain ⟨B,hB,hb,he⟩ := h.transport
  refine ⟨by rw [add_zero],h.continuous.comp (continuous_const.add continuous_id).continuousOn hm',
    h.velocity.comp (continuous_const.add continuous_id).continuousOn hm',
    shift h.dissipation hd.1 le_rfl,fun _ hr => h.curl _ (hm' hr),?_,?_,
    fun r => B (d+r),hμ.ae (ae_restrict_of_ae_restrict_of_subset hs hB),?_⟩
  · intro r hr
    change Prescribed dom 0 (u (d+r))
    rw [← hn (d+r) (hm hr)]
    exact h.normal _ (hm' hr)
  · filter_upwards [hμ.ae (ae_restrict_of_ae_restrict_of_subset hs h.trace),
        ae_restrict_mem measurableSet_Icc] with r htr hr
    change HasTrace dom 0 (z (d+r)) (W (d+r))
    rw [← hp (d+r) (hm hr)]
    exact htr
  have heq : (fun r => B (d+r) - ν • W (d+r) + turnField Ω (F (d+r))) =ᵐ[
      volume.restrict (Icc 0 (T-d))]
      (fun r => B (d+r) - ν • W (d+r) + turnField Ω (J r)) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    rw [hj _ (hm hr),add_sub_cancel_left]
  exact ⟨(shift hb hd.1 le_rfl).ae_eq heq,(restart_flux he hb hd).congr_flux heq⟩

/-- Compatibility of the energy velocity and scalar formulations
with homogeneous boundary conditions, including both endpoint values. -/
theorem of_curl_path {x : X Ω} {e : EnergyVelocity Ω ν T (val Ω x) F}
    (dom : Domain Ω Γ) (hT : 0 ≤ T) (p : CurlPath e) :
    WallData.Solution dom ν T F 0 0 (curl Ω x) p.z p.G (fun t => dom.tangent (p.z t)) := by
  obtain ⟨_,⟨l⟩⟩ := dom.velocity_interpolation
  refine ⟨(p.value 0 (left_mem_Icc.mpr hT) x e.initial.symm).symm,p.continuous,
    (Fields.tangent_uniform dom).continuous.comp_continuousOn p.continuous,
    p.dissipation,fun t _ => (isCurl_iff _ _).mpr (curl_tangent dom (p.z t)),?_,?_,
    fun t => advect (e.w t) (curl Ω (e.w t)),?_,p.flux,p.equation⟩
  · intro t _
    change Prescribed dom 0 (dom.tangent (p.z t))
    simpa only [zero_add] using prescribed_add (prescribed_zero (q := 0) dom (fun _ _ => rfl)) (p.z t)
  · let hh : ContDiff ℝ ∞ (fun _ : Plane => (0:ℝ)) := contDiff_const
    have hz : read dom hh.continuous = 0 := by
      apply Lp.ext
      exact (read_ae dom hh.continuous).trans (Lp.coeFn_zero _ _ _).symm
    have hg : read dom (smooth_gradient hh).continuous = 0 := by
      apply Lp.ext
      filter_upwards [read_ae dom (smooth_gradient hh).continuous,Lp.coeFn_zero Vec 2
        (volume.restrict Ω)] with x hx hx'
      rw [hx,hx']
      simp [Spatial.gradient]
    filter_upwards [p.gradient] with t ht
    exact ⟨_,hh,fun _ _ => rfl,by rwa [hz,hg,sub_zero,sub_zero]⟩
  · filter_upwards [p.gradient,p.agrees] with t ht ht'
    change p.z t = curl Ω (e.w t) at ht'
    rw [ht',Domain.tangent,reconstruction_curl]
    rw [ht'] at ht
    exact advect_ae l (e.w t) ht

theorem tail_identity (c : Wall dom) (hν : 0 < ν) (hT : 0 < T) (hf : MemLp F 2 τ)
    (x : X Ω) (h : WallData.Solution dom ν T F 0 0 (curl Ω x) z W u)
    (e : EnergyVelocity Ω ν T (val Ω x) F) : (u T).val 0 = e.U T := by
  obtain ⟨p⟩ := dom.strong_evolution hν T hT x F hf e
  have hs : Smooth c 0 := contDiff_const
  have hk := of_smooth (T := T) hs hs (fun _ _ => by simp [Wall.Balanced,Wall.restriction])
  have ht := right_mem_Icc.mpr hT.le
  have he := (hk.unique (p := ()) hν hT.le h (of_curl_path dom hT.le p)).2.2 ht
  rw [he]
  dsimp only
  obtain ⟨y,hy⟩ := p.strong T ht
  rw [← p.value T ht y hy,Domain.tangent,reconstruction_curl]
  exact hy

end Planar.Approximation.Bounded
