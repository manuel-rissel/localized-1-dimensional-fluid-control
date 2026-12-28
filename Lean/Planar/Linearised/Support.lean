module

public import Planar.Linearised.Wall

/-! # Integral preservation and one compact support for all initial and final times

The velocity is reconstructed by the actual bounded-domain inverse curl.
The support argument is at the L² level. Outside the tube the equivalence
class vanishes almost everywhere, without choosing pointwise values at
exceptional space-time points.
-/
@[expose] public noncomputable section
namespace Planar.Linearised.Wall
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology ContDiff InnerProductSpace
variable {S : ℝ} {Ω Γ : Set Plane}
local notation "I" => Time S
local notation "μΩ" => volume.restrict Ω
set_option maxHeartbeats 1800000

-- The exterior projection used in Planar.InteriorProof.TransportSupport.
private theorem cutoff {B : Set Plane} (hb : MeasurableSet B) :
    ∃ L : Scalar Ω →L[ℝ] Scalar Ω, ∀ f : Scalar Ω,
      L f = 0 ↔ ∀ᵐ x ∂volume.restrict Ω, x ∉ B → f x = 0 := by
  let F (f : Scalar Ω) := ((Lp.memLp f).indicator hb.compl).toLp _
  have hf (f : Scalar Ω) : ⇑(F f) =ᵐ[volume.restrict Ω] Bᶜ.indicator f :=
    ((Lp.memLp f).indicator hb.compl).coeFn_toLp
  let M : Scalar Ω →ₗ[ℝ] Scalar Ω := {
    toFun := F
    map_add' := by
      intro f g
      apply Lp.ext
      filter_upwards [hf (f+g),Lp.coeFn_add f g,Lp.coeFn_add (F f) (F g),hf f,hf g]
        with x hx ha hb' hf' hg'
      rw [hx,hb',Pi.add_apply,hf',hg']
      by_cases h : x ∈ Bᶜ
      · rw [indicator_of_mem h,indicator_of_mem h,indicator_of_mem h,ha,Pi.add_apply]
      · rw [indicator_of_notMem h,indicator_of_notMem h,indicator_of_notMem h,zero_add]
    map_smul' := by
      intro c f
      apply Lp.ext
      filter_upwards [hf (c • f),Lp.coeFn_smul c f,Lp.coeFn_smul c (F f),hf f]
        with x hx ha hb' hf'
      by_cases h : x ∈ Bᶜ <;> simp [hx,hb',hf',h,ha] }
  have hn (f : Scalar Ω) : ‖M f‖ ≤ 1 * ‖f‖ := by
    rw [one_mul]
    apply Lp.norm_le_norm_of_ae_le
    change ∀ᵐ x ∂volume.restrict Ω, ‖F f x‖ ≤ ‖f x‖
    filter_upwards [hf f] with x hx
    by_cases h : x ∈ Bᶜ <;> simp [hx,h]
  refine ⟨M.mkContinuous 1 hn,fun f => ?_⟩
  change F f = 0 ↔ _
  rw [Lp.eq_zero_iff_ae_eq_zero]
  constructor
  · intro h
    filter_upwards [h,hf f] with x hx he hx'
    exact (indicator_of_mem (show x ∈ Bᶜ from hx') f).symm.trans (he.symm.trans hx)
  · intro h
    filter_upwards [h,hf f] with x hx he
    by_cases hh : x ∈ Bᶜ
    · exact he.trans ((indicator_of_mem hh f).trans (hx hh))
    · exact he.trans (indicator_of_notMem hh _)

def Supported (A : Set Plane) (f : Scalar Ω) := ∀ᵐ x ∂μΩ, x ∉ A → f x = 0

variable (dom : Domain Ω Γ) (F : Flow S (volume.restrict Ω))
  (q : Time S → Plane → ℝ) (N : Perturbation S (Scalar Ω))
  (hN : ∀ t : Time S, ∀ w : Scalar Ω,
    ⇑(N.op t w) =ᵐ[volume.restrict Ω] fun x => ⟪gradient (q t) x,curlVelocity dom w x⟫_ℝ)

include hN in
theorem preserved_integral (hs : ∀ r, ContDiff ℝ ∞ (q r))
    (w : Scalar Ω) (s t : I) :
    (∫ x in Ω, F.transport.run N w 0 (s,t) x) = ∫ x in Ω, w x := by
  let := Planar.WallData.finite dom
  let L : Scalar Ω →L[ℝ] ℝ := innerSL ℝ (Lp.const 2 μΩ (1:ℝ))
  have he (v : Scalar Ω) : L v = ∫ x in Ω, v x := by
    change inner ℝ (Lp.const 2 μΩ (1:ℝ)) v = _
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_const 2 μΩ (1:ℝ)] with x hx
    rw [hx]
    simp
  rw [← he,← he]
  apply Kernel.run_conservation
  · intro a b v
    rw [he,he,F.integral_eq]
  · intro r v
    exact (he _).trans (perturbation_zero dom (hs r) (hN r v))

include hN in
/-- The common tube in the last paragraph on page 107. -/
theorem compact_support (hinside : ∀ s t, MapsTo (F.Φ t s) Ω Ω)
    {A : Set Plane} (hc : IsCompact A) (ha : A ⊆ Ω) (hq : ∀ r, tsupport (q r) ⊆ A)
    (w : Scalar Ω) (hw : Supported A w) (g : C(I,Scalar Ω)) (hg : ∀ r, Supported A (g r)) :
    ∃ B : Set Plane, IsCompact B ∧ B ⊆ Ω ∧
      ∀ s t : I, Supported B (F.transport.run N w g (s,t)) := by
  let Ψ : (I × I) × Plane → Plane := fun p => F.Φ p.1.1 p.1.2 p.2
  let B := Ψ '' (univ ×ˢ A)
  have hΨ : Continuous Ψ := (F.joint.comp continuous_fst).eval continuous_snd
  have hb : IsCompact B := (isCompact_univ.prod hc).image hΨ
  refine ⟨B,hb,image_subset_iff.mpr (fun p hp => hinside _ _ (ha hp.2)),?_⟩
  obtain ⟨L,hL⟩ := cutoff (Ω := Ω) hb.measurableSet
  have htr (t r : I) {v : Scalar Ω} (hv : Supported A v) : L (F.transport.op t r v) = 0 := by
    apply (hL _).mpr
    filter_upwards [F.formula t r v,(F.area r t).quasiMeasurePreserving.ae hv] with x hx he hn
    refine hx.trans (he (fun hh => hn ?_))
    exact ⟨((t,r),F.Φ r t x),⟨mem_univ _,hh⟩,by simp only [Ψ,F.compose,F.identity]⟩
  have hint (t s : I) {v : I → Scalar Ω} (hv : Continuous v) (hh : ∀ r, Supported A (v r)) :
      L (∫ r in (s:ℝ)..(t:ℝ), F.transport.carry t v r) = 0 := by
    rw [← L.intervalIntegral_comp_comm ((F.transport.carry_continuous t hv).intervalIntegrable _ _)]
    simp only [Kernel.carry,htr _ _ (hh _),intervalIntegral.integral_zero]
  intro s t
  have h := F.transport.equation_A_17 N w g s
  apply (hL _).mp
  have he := h.2 t
  dsimp only at he
  rw [he,map_sub,map_add,htr t s hw,hint t s g.continuous hg,zero_add]
  have hn : Continuous (fun r => N.op r (F.transport.run N w g (s,r))) :=
    N.strong.comp (continuous_id.prodMk h.1)
  rw [hint t s hn,sub_zero]
  intro r
  filter_upwards [hN r (F.transport.run N w g (s,r))] with x hx he
  have hd := fderiv_of_notMem_tsupport ℝ (fun h => he (hq r h))
  simp [hx,Spatial.gradient,hd]

end Planar.Linearised.Wall
