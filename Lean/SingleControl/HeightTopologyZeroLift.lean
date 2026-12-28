module
public import SingleControl.HeightTopologyZeroEquation

/-! # Harmonic removal of both normal boundary data -/

@[expose] public noncomputable section
namespace SingleControl.HeightTopology
open Set Filter TopologicalSpace Planar.ArcControl LocalizedBoundary.Spatial
open SingleControl.Inlet
open scoped ContDiff Topology Distributions

variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p r : Densities c}


open LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Wall.Kinetic
open MeasureTheory Planar.InletProof
open scoped InnerProductSpace

namespace Flow
variable {q α β : ℝ → ℝ} {ν T : ℝ} (m : Flow p q ν T α β) {a b : ℝ} {P : ℝ → H Ω}

open Cone.Rough

structure Potential (B : ℝ → H Ω) : Prop where
  continuous : Continuous B
  off : ∀ t, α t = 0 → β t = 0 → B t = 0
  curl : ∀ t, ∃ j : H1 Ω, j.val 0 = B t ∧ curlJet Ω j.val = 0
  tangent : ∀ t ∈ Icc 0 T, m.U t - B t ∈ Solenoidal Ω

private theorem flux_integrable (p : Densities c) {f : Plane → ℝ} (hf : Continuous f) :
    IntegrableOn (fun x => f (c.ξ x) * (p.v x - p.u x)) (region c) := by
  exact (((hf.comp c.smooth.continuous).mul (flux_on p).1.continuous).integrable_of_hasCompactSupport
    (flux_on p).compact.mul_left).integrableOn

theorem potential (dom : Domain Ω Γ) (hα : Continuous α) (hβ : Continuous β)
    {k d : ℝ} (hk : k ≠ 0) (hr : ∀ x, flux r x = (q x + d * flux p x) / k) :
    ∃ B, m.Potential B := by
  obtain ⟨Y,hY⟩ := harmonic_lift dom p
  obtain ⟨Z,hZ⟩ := harmonic_lift dom r
  let B (t : ℝ) := (α t-d*β t) • Y + (k*β t) • Z
  refine ⟨B,⟨((hα.sub (continuous_const.mul hβ)).smul continuous_const).add
    ((continuous_const.mul hβ).smul continuous_const),fun t hu hv => by simp [B,hu,hv],?_,?_⟩⟩
  · intro t
    obtain ⟨u,hu,hu'⟩ := hY.curl
    obtain ⟨v,hv,hv'⟩ := hZ.curl
    refine ⟨(α t-d*β t) • u + (k*β t) • v,?_,?_⟩
    · change ((α t-d*β t) • u.val + (k*β t) • v.val) 0 = B t
      rw [PiLp.add_apply,PiLp.smul_apply,PiLp.smul_apply,hu,hv]
    change curlJet Ω ((α t-d*β t) • u.val + (k*β t) • v.val) = _
    rw [map_add,map_smul,map_smul,hu',hv',smul_zero,smul_zero,zero_add]
  intro t ht f hf hc
  change ⟪gradTest Ω f hf hc,m.U t - ((α t-d*β t) • Y + (k*β t) • Z)⟫_ℝ = 0
  rw [inner_sub_right,inner_add_right,real_inner_smul_right,real_inner_smul_right,
    gradTest,inner_ofTest,inner_ofTest,inner_ofTest,sub_eq_zero,m.normal t ht f hf hc,
    hY.normal f hf hc,hZ.normal f hf hc,← integral_const_mul,← integral_const_mul,
    ← integral_add ((flux_integrable p hf.continuous).const_mul (α t-d*β t))
      ((flux_integrable r hf.continuous).const_mul (k*β t))]
  apply setIntegral_congr_fun (measurableSet_Ioo.union measurableSet_Ioo)
  intro x _
  change f (c.ξ x) * (α t * flux p x + β t * q x) =
    (α t-d*β t) * (f (c.ξ x) * flux p x) + (k*β t) * (f (c.ξ x) * flux r x)
  rw [hr]
  field_simp
  ring

variable {m} {B : ℝ → H Ω}

theorem Potential.orthogonal (h : m.Potential B) (dom : Domain Ω Γ)
    {v : H Ω} (hv : v ∈ Solenoidal Ω) (t : ℝ) : ⟪v,B t⟫_ℝ = 0 := by
  obtain ⟨u,hu,hc⟩ := h.curl t
  have hg : GradientLimit Ω (B t) := by
    apply dom.weakPotential
    intro f
    have hz := curl_force _ ((isCurl_iff _ _).mpr hc) f
    rw [hu,inner_zero_right] at hz
    have he : ⟪testGrad Ω f,turnField Ω (B t)⟫_ℝ = 0 :=
      neg_injective ((MotionCurl.turn_force _ f).symm.trans hz)
    rw [pairing_turnField,he,neg_zero]
  obtain ⟨q',h',k,hl⟩ := hg
  rw [real_inner_comm]
  exact tendsto_nhds_unique (hl.inner (𝕜 := ℝ) (tendsto_const_nhds (x := v)))
    (tendsto_const_nhds.congr fun i => (hv _ (h' i) (k i)).symm)

theorem Potential.jet (h : m.Potential B) {t : ℝ} (ht : t ∈ Ioc 0 T) :
    ∃ v : X Ω, val Ω v = m.U t - B t ∧ Spatial.curl Ω v = m.ω t := by
  obtain ⟨u,hu,hc⟩ := h.curl t
  have h0 : ((m.u t).val - u.val) 0 = m.U t - B t := by rw [PiLp.sub_apply,m.value t ht,hu]
  have hv : (m.u t).val - u.val ∈ X Ω :=
    ⟨(H1 Ω).sub_mem (m.u t).property u.property,
      show ((m.u t).val - u.val) 0 ∈ Solenoidal Ω from
        h0.symm ▸ h.tangent t (Ioc_subset_Icc_self ht)⟩
  refine ⟨⟨_,hv⟩,h0,?_⟩
  change curlJet Ω ((m.u t).val - u.val) = _
  rw [map_sub,(isCurl_iff _ _).mp (m.curl t ht),hc,sub_zero]

private theorem paired {v : H Ω} (h : m.Potential B) (dom : Domain Ω Γ) (hp : m.Transport P)
    (ha : 0 < a) (haT : a < T) (hv : v ∈ Solenoidal Ω) (hb : b ∈ Icc a T) :
    ⟪v,(m.U b-B b) - (m.U a-B a)⟫_ℝ =
      ⟪turnField Ω v,∫ s in a..b, m.fluxField P s⟫_ℝ := by
  rw [sub_sub_sub_comm,inner_sub_right,inner_sub_right (𝕜 := ℝ) v (B b),
    h.orthogonal dom hv,h.orthogonal dom hv,sub_zero,sub_zero]
  exact m.tangent_increment dom hp ha haT hv hb

theorem Potential.balance (h : m.Potential B) (dom : Domain Ω Γ) (hp : m.Transport P)
    (ha : 0 < a) (haT : a < T) (hb : b ∈ Icc a T) :
    ‖m.U b-B b‖^2 - ‖m.U a-B a‖^2 =
      2 * ∫ s in a..b, ⟪turnField Ω (m.U s-B s),m.fluxField P s⟫_ℝ := by
  have hz : ContinuousOn (fun s => m.U s - B s) (Icc a b) :=
    (m.continuous.sub h.continuous.continuousOn).mono (Icc_subset_Icc ha.le hb.2)
  refine Wall.Kinetic.chain (z := fun s => m.U s - B s) (A := m.fluxField P) (G := fun s => turnField Ω (m.U s - B s)) ha hb.1 hz
    ((turnField Ω).continuous.comp_continuousOn hz)
    ((m.flux_energy hp ha).mono_measure (Measure.restrict_mono_set _ (Icc_subset_Icc_right hb.2))) ?_
  intro t ht r hr
  have hv := h.tangent t (Icc_subset_Icc ha.le hb.2 ht)
  exact paired h dom hp ha haT hv ⟨hr.1,hr.2.trans hb.2⟩

end Flow
end SingleControl.HeightTopology
