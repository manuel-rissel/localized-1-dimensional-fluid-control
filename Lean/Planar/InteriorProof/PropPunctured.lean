module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.InteriorProof.WallDensity
public import Planar.InteriorProof.PropPatch
public import Planar.InteriorProof.Convection
public import FlowAnalysis.ZeroMeanTests

/-!
# Polynomial continuation through a punctured domain

For the point evaluation argument of Lemma 6.2, the domain of harmonicity
may omit the point at which the velocity is prescribed. Testing the
Laplacian inside the initial disk removes the radial coefficient. Weak
unique continuation on the remaining connected open set then identifies
the scalar dual with its affine representative there.
-/

@[expose] public section
noncomputable section
namespace Planar.Interior
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology ContDiff InnerProductSpace

variable {Ω Γ D U : Set Plane}

theorem four_lap_on_domain (p : Four) {v : Plane → ℝ}
    (hv : ContDiff ℝ ∞ v) (hc : HasCompactSupport v) (hs : tsupport v ⊆ Ω) :
    (∫ x in Ω, p.eval x * planarLap v x) = 4 * p.radial * ∫ x, v x := by
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero ?_).trans (integral_four_lap p hv hc)
  intro x hx
  have hh : x ∉ tsupport (planarLap v) := fun h => hx (hs (planarLap_support v h))
  rw [image_eq_zero_of_notMem_tsupport hh,mul_zero]

theorem weak_polynomial (dom : Domain Ω Γ) (hU : IsOpen U)
    (hconn : IsPreconnected U) (hsub : U ⊆ Ω) (hD : IsOpen D)
    (hDU : D ⊆ U) (hne : D.Nonempty) {ψ : Scalar Ω} {p : Four}
    (hψ : ∀ᵐ x ∂volume.restrict Ω, x ∈ D → ψ x = p.eval x)
    (hlap : ∀ v : Plane → ℝ, ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ U →
      (∫ x in Ω, ψ x * planarLap v x) = 0) :
    p.radial = 0 ∧ ⇑ψ =ᵐ[volume.restrict U] p.eval := by
  have hr : p.radial = 0 := by
    obtain ⟨v,⟨hv,hc,hs⟩,_,h1⟩ := FlowAnalysis.ZeroMeanTests.exists_normalized_test hD hne
    have he : (∫ x in Ω, p.eval x * planarLap v x) = ∫ x in Ω, ψ x * planarLap v x := by
      apply integral_congr_ae
      filter_upwards [hψ] with x hx
      by_cases h : x ∈ D
      · rw [hx h]
      · have hz : x ∉ tsupport (planarLap v) := fun ht => h (hs (planarLap_support v ht))
        rw [image_eq_zero_of_notMem_tsupport hz,mul_zero,mul_zero]
    rw [four_lap_on_domain p hv hc (hs.trans (hDU.trans hsub)),h1,
      hlap v hv hc (hs.trans hDU)] at he
    linarith
  let r : Plane → ℝ := fun x => ψ x - p.eval x
  have hh : WeakHarmonic U (Ω.indicator r) := by
    intro v hv hc hs
    rw [coordinate_eq_planarLap]
    simp_rw [← Set.indicator_mul_left Ω r (planarLap v)]
    rw [integral_indicator dom.isOpen.measurableSet]
    have hm : MemLp (planarLap v) 2 (volume.restrict Ω) :=
      (planarLap_smooth hv).continuous.memLp_of_hasCompactSupport
        (hc.of_isClosed_subset (isClosed_tsupport _) (planarLap_support v))
    have h₁ : Integrable (fun x => ψ x * planarLap v x) (volume.restrict Ω) := (Lp.memLp ψ).integrable_mul hm
    have h₂ : Integrable (fun x => p.eval x * planarLap v x) (volume.restrict Ω) := (p.memLp dom).integrable_mul hm
    simp only [r,sub_mul]
    rw [integral_sub h₁ h₂,hlap v hv hc hs,four_lap_on_domain p hv hc (hs.trans hsub),
      hr,mul_zero,zero_mul,sub_zero]
  let : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.mpr
    ((measure_mono subset_closure).trans_lt dom.bounded.isCompact_closure.measure_lt_top).ne
  have hi : IntegrableOn r Ω := ((Lp.memLp ψ).integrable (by norm_num)).sub
    ((p.memLp dom).integrable (by norm_num))
  have hd : ∀ᵐ x, x ∈ D → Ω.indicator r x = 0 := by
    filter_upwards [(ae_restrict_iff' dom.isOpen.measurableSet).mp hψ] with x hx hxD
    have hxΩ := hsub (hDU hxD)
    rw [indicator_of_mem hxΩ]
    exact sub_eq_zero.mpr (hx hxΩ hxD)
  have hu := hh.unique (hi.integrable_indicator dom.isOpen.measurableSet).locallyIntegrable
    hU hconn hD hne hDU hd
  refine ⟨hr,?_⟩
  filter_upwards [ae_restrict_of_ae hu,ae_restrict_mem hU.measurableSet] with x hx hxU
  specialize hx hxU
  rw [indicator_of_mem (hsub hxU)] at hx
  exact sub_eq_zero.mp hx

theorem punctured_polynomial (dom : Domain Ω Γ) (hU : IsOpen U)
    (hconn : IsPreconnected U) (hsub : U ⊆ Ω) (hD : IsOpen D)
    (hDU : D ⊆ U) (hne : D.Nonempty) {ψ : Scalar Ω}
    (hψ : ∀ u : tests dom D, ⟪ψ, curl Ω u.val⟫_ℝ = 0)
    (hlap : ∀ v : Plane → ℝ, ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ U →
      (∫ x in Ω, ψ x * planarLap v x) = 0) :
    ∃ p : Four, p.radial = 0 ∧ ⇑ψ =ᵐ[volume.restrict U] p.eval := by
  have hl : LocalCurls (tests dom D) D := (tests_le_iff dom).mp le_rfl
  have horth : CurlOrthogonal (tests dom D) ψ := fun v hv => hψ ⟨v,hv⟩
  obtain ⟨p,hp⟩ := local_polynomial dom hD (hDU.trans hsub) hne hl horth
  refine ⟨p,weak_polynomial dom hU hconn hsub hD hDU hne ?_ hlap⟩
  filter_upwards [patch_ae hD (hDU.trans hsub) hp,p.coe_scalar dom] with x hx he hxD
  exact (hx hxD).trans he

end Planar.Interior
