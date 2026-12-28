module
public import SingleControl.HeightTopologyZeroFlux

/-! # Velocity increments for two independent normal inputs -/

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

open LocalizedBoundary.MotionCurl

private theorem interior_zero (dom : Domain Ω Γ) {q : Plane → ℝ} (hs : tsupport q ⊆ Ω)
    {y : ℝ} (hy : y ∈ Planar.ArcControl.region c) : q (c.ξ y) = 0 := by
  apply image_eq_zero_of_notMem_tsupport
  intro hx
  have hw := c.frontier_mem dom ((union_subset_union Ioo_subset_Icc_self Ioo_subset_Icc_self) hy)
  exact hw.2 (dom.isOpen.interior_eq.symm ▸ hs hx)

theorem divergence_free (dom : Domain Ω Γ) {t : ℝ} (ht : t ∈ Ioc 0 T) :
    ∀ᵐ x ∂volume.restrict Ω, (m.u t).val 1 x 0 + (m.u t).val 2 x 1 = 0 := by
  have hz := Lp.coeFn_zero ℝ 2 (volume.restrict Ω)
  refine Filter.EventuallyEq.trans (f := fun x => (m.u t).val 1 x 0 + (m.u t).val 2 x 1)
    (laplacian_ae dom.isOpen (m.u t) 0 ?_) hz
  intro q hq hk hs
  have hi : (∫ x in Ω, q x * (0 : Scalar Ω) x) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hz] with x hx
    rw [hx,Pi.zero_apply,mul_zero]
  rw [gradTest,inner_ofTest,m.value t ht,m.normal t (Ioc_subset_Icc_self ht) q hq hk,hi,neg_zero]
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro y hy
  rw [interior_zero dom hs hy,zero_mul]


private def rotated (q : TestSpace Ω) := turn ∘ gradient (representative Ω q)

private theorem rotated_test (q : TestSpace Ω) :
    ContDiff ℝ ∞ (rotated q) ∧ HasCompactSupport (rotated q) ∧
    tsupport (rotated q) ⊆ Ω ∧ ∀ x, divergence (rotated q) x = 0 := by
  obtain ⟨hp,k,hs,_⟩ := representative_represents q
  refine ⟨turn.contDiff.comp (smooth_gradient hp),
    (compact_gradient k).comp_left (map_zero turn),?_,divergence_turn_gradient hp⟩
  apply (tsupport_comp_subset (map_zero turn) _).trans
  change tsupport (gradMap ∘ fderiv ℝ (representative Ω q)) ⊆ Ω
  exact (tsupport_comp_subset (map_zero gradMap) _).trans ((tsupport_fderiv_subset ℝ).trans hs)

theorem weak (dom : Domain Ω Γ) (hp : m.Transport P) (q : TestSpace Ω)
    (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) (hts : tsupport χ ⊆ Ioo 0 T) :
    (∫ t in Ioo 0 T, deriv χ t * ⟪q.val,m.ω t⟫_ℝ +
      χ t * ⟪testGrad Ω q,m.fluxField P t⟫_ℝ) = 0 := by
  obtain ⟨hφ,hk,hj,hd⟩ := rotated_test q
  refine Eq.trans (integral_congr_ae ?_) (m.momentum _ hφ hk hj hd χ hχ hc hts).2.2
  filter_upwards [ae_restrict_mem measurableSet_Ioo,m.vorticity,hp.product] with t ht hD hP
  have ht' := Ioo_subset_Ioc_self ht
  have hw := m.curl t ht'
  have hs := (stress_test dom _ (m.divergence_free dom ht') hw q).2
  have hv := viscous_test _ hw (fun i => m.Dω i t) (by
    intro i ψ hψ hk' _
    rw [hD i ψ hψ hk']
    simp) q
  have he : ⟪testGrad Ω q,P t⟫_ℝ = ∫ x in Ω, ⟪testGrad Ω q x,m.ω t x • m.U t x⟫_ℝ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hP] with x hx using by rw [hx]
  rw [fluxField,inner_sub_right,real_inner_smul_right,m.gradient_pair,he,
    ← m.value t ht',residual_pair ν _ _ hφ hk χ]
  unfold rotated
  rw [hs,hv,Pi.zero_apply,turn_force 0 q,map_zero,inner_zero_right]
  change _ = -deriv χ t * forcePair _ (fun y => turn (gradient (representative Ω q) y)) + _
  rw [curl_force _ hw q]
  ring

theorem flux_increment (dom : Domain Ω Γ) (hp : m.Transport P) (q : TestSpace Ω)
    (ha : 0 < a) (haT : a < T) {t : ℝ} (ht : t ∈ Icc a T) :
    ⟪q.val,m.ω t - m.ω a⟫_ℝ = ⟪testGrad Ω q,∫ s in a..t, m.fluxField P s⟫_ℝ := by
  have hc : ContinuousOn m.ω (Icc a T) :=
    m.curl_continuous.mono fun _ hx => ⟨ha.trans_le hx.1,hx.2⟩
  have hi := (m.flux_energy hp ha).integrable (by norm_num)
  have hi' : IntervalIntegrable (m.fluxField P) volume a t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      (IntegrableOn.mono_set hi (Icc_subset_Icc_right ht.2))
  refine Eq.trans ?_ ((innerSL ℝ (testGrad Ω q)).intervalIntegral_comp_comm hi')
  rw [inner_sub_right]
  refine time_increment haT (continuousOn_const.inner hc)
    ((innerSL ℝ (testGrad Ω q)).integrable_comp hi) ?_ t ht
  intro χ hχ hk hs
  have hm := m.weak dom hp q χ hχ hk (hs.trans (Ioo_subset_Ioo_left ha.le))
  have hz (s : ℝ) (hn : s ∉ Ioo a T) :
      deriv χ s * ⟪q.val,m.ω s⟫_ℝ + χ s * ⟪testGrad Ω q,m.fluxField P s⟫_ℝ = 0 := by
    have hh : s ∉ tsupport χ := fun h => hn (hs h)
    rw [deriv_of_notMem_tsupport hh,image_eq_zero_of_notMem_tsupport hh,zero_mul,zero_mul,add_zero]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun s hn =>
    hz s (fun h => hn (Ioo_subset_Ioo_left ha.le h))),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero hz] at hm
  exact hm

theorem rotated_identity (q : TestSpace Ω) {t : ℝ} (ht : t ∈ Ioc 0 T) :
    ⟪q.val,m.ω t⟫_ℝ = ⟪testGrad Ω q,turnField Ω (m.U t)⟫_ℝ := by
  rw [← m.value t ht]
  exact neg_injective (((curl_force _ (m.curl t ht) q).symm).trans
    (MotionCurl.turn_force _ q))

/-- The scalar equation on rotated test gradients determines the increment
against every tangent solenoidal field, including non-smooth fields. -/
theorem tangent_increment (dom : Domain Ω Γ) (hp : m.Transport P)
    (ha : 0 < a) (haT : a < T)
    {v : H Ω} (hv : v ∈ Solenoidal Ω) {t : ℝ} (ht : t ∈ Icc a T) :
    ⟪v,m.U t - m.U a⟫_ℝ = ⟪turnField Ω v,∫ s in a..t, m.fluxField P s⟫_ℝ := by
  let B := ∫ s in a..t, m.fluxField P s
  let W := m.U t - m.U a + turnField Ω B
  have hg : GradientLimit Ω W := by
    apply dom.weakPotential
    intro q
    have he := m.flux_increment dom hp q ha haT ht
    rw [inner_sub_right,m.rotated_identity q ⟨ha.trans_le ht.1,ht.2⟩,
      m.rotated_identity q ⟨ha,haT.le⟩,← inner_sub_right,← map_sub,pairing_turnField] at he
    rw [show W = m.U t - m.U a + turnField Ω B from rfl,inner_add_left,turnField_inner,
      real_inner_comm (testGrad Ω q)]
    exact neg_eq_iff_add_eq_zero.mp he
  obtain ⟨q,h,k,hl⟩ := hg
  have hzero : ⟪W,v⟫_ℝ = 0 := tendsto_nhds_unique
    (hl.inner (𝕜 := ℝ) (tendsto_const_nhds (x := v)))
    (tendsto_const_nhds.congr fun i => (hv _ (h i) (k i)).symm)
  rw [real_inner_comm] at hzero
  unfold W at hzero
  rw [inner_add_right,pairing_turnField,real_inner_comm (turnField Ω v),
    ← sub_eq_add_neg,sub_eq_zero] at hzero
  exact hzero

end Flow
end SingleControl.HeightTopology
