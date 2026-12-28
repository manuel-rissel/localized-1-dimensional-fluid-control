module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.InteriorProof.Average
public import Planar.InteriorProof.AffineTest
public import Planar.InteriorProof.PropPunctured
public import Planar.InteriorProof.Admissible

/-!
# Point values in Lemma 6.2

Average inside a small ball avoiding the support of the test loads.
The Riesz representative of an annihilator is affine off that ball.
Testing with a compact stream affine on the ball kills the annihilator.
The admissible split subsequently preserves this evaluation.
-/

@[expose] public noncomputable section
namespace Planar.Interior.Tests
open Metric Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology ContDiff InnerProductSpace
variable {Ω Γ D : Set Plane} {dom : Domain Ω Γ} {x : Plane}

theorem enlarge {U : Set Plane} (h : U ⊆ D) (u : tests dom U) (hx : x ∈ Ω) :
    ∃ v : tests dom D, field v x = field u x := by
  obtain ⟨⟨f,hf,hs⟩,hm⟩ := (tests_iff dom _).mp u.property
  let v : tests dom D := ⟨u.val,(tests_iff dom _).mpr ⟨⟨f,hf,hs.trans h⟩,hm⟩⟩
  refine ⟨v,?_⟩
  have he : velocity v =ᵐ[volume.restrict Ω] velocity u :=
    (velocity_ae v).symm.trans (velocity_ae u)
  rw [field_eq,field_eq,Measure.eqOn_open_of_ae_eq he dom.isOpen
    (velocity_smooth v).continuous.continuousOn (velocity_smooth u).continuous.continuousOn hx]

theorem point_annihilator (dom : Domain Ω Γ) (hD : IsOpen D) (hsub : D ⊆ Ω)
    (hne : D.Nonempty) (hx : x ∈ Ω) (L : Plane →L[ℝ] ℝ)
    (hL : ∀ u : tests dom D, L (field u x) = 0) (y : Plane) : L y = 0 := by
  obtain ⟨r,R,hr,hR,hb,hne'⟩ := small_excision dom.isOpen hx hD hne
  have hb' := (closedBall_subset_closedBall hR.le).trans hb
  obtain ⟨A,hA⟩ := averaged_field dom hr hb'
  let ψ := (InnerProductSpace.toDual ℝ (Scalar Ω)).symm (L.comp A)
  have hψ (z : Scalar Ω) : ⟪ψ,z⟫_ℝ = L (A z) := by
    unfold ψ
    rw [InnerProductSpace.toDual_symm_apply]
    rfl
  have horth (u : tests dom (D \ closedBall x r)) : ⟪ψ,curl Ω u.val⟫_ℝ = 0 := by
    have hh (z : Plane) (hz : z ∈ closedBall x r) : planarLap (stream u) z = 0 :=
      (laplacian u z (hb' hz)).trans (image_eq_zero_of_notMem_tsupport
        (fun h => (support u h).2 hz))
    have he : A (curl Ω u.val) = field u x :=
      hA (smooth u) hh (by rw [reconstruction_curl]; exact velocity_ae u)
    obtain ⟨v,hv⟩ := enlarge (D := D) sdiff_subset u hx
    rw [hψ,he,← hv,hL]
  have hzero (v : Plane → ℝ) (hv : ContDiff ℝ ∞ v) (hc : HasCompactSupport v)
      (hs : tsupport v ⊆ Ω \ closedBall x r) : (∫ z in Ω, ψ z * planarLap v z) = 0 := by
    have haway (z : Plane) (hz : z ∈ closedBall x r) : z ∉ tsupport v :=
      fun he => (hs he).2 hz
    have hh (z : Plane) (hz : z ∈ closedBall x r) : planarLap v z = 0 :=
      image_eq_zero_of_notMem_tsupport (fun ht => haway z hz (planarLap_support v ht))
    rw [laplace_pairing dom hψ hA hv hc (hs.trans sdiff_subset) hh]
    simp [Extension.field,fderiv_of_notMem_tsupport ℝ (haway x (mem_closedBall_self hr.le))]
    exact map_zero L
  let _ := dom.simplyConnected
  have hp : IsPreconnected Ω := isPreconnected_iff_preconnectedSpace.mpr inferInstance
  have ho : IsOpen (Ω \ closedBall x r) := dom.isOpen.sdiff isClosed_closedBall
  obtain ⟨p,hrp,he⟩ := punctured_polynomial dom ho (puncture_connected hp hR hb)
    sdiff_subset (hD.sdiff isClosed_closedBall) (fun _ hz => ⟨hsub hz.1,hz.2⟩) hne' horth hzero
  obtain ⟨v,hv,hc,hs,hh,hval⟩ := affine_test dom.isOpen hr hR hb y
  rw [← hval,← laplace_pairing dom hψ hA hv hc hs hh]
  calc
    _ = ∫ z in Ω, p.eval z * planarLap v z := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem dom.isOpen.measurableSet,
        ae_restrict_of_ae ((ae_restrict_iff' ho.measurableSet).mp he)] with z hz he'
      by_cases ht : z ∈ closedBall x r
      · simp [hh z ht]
      · rw [he' ⟨hz,ht⟩]
    _ = 0 := by rw [four_lap_on_domain p hv hc hs,hrp,mul_zero,zero_mul]

theorem allValues (dom : Domain Ω Γ) (hD : IsOpen D) (hsub : D ⊆ Ω)
    (hne : D.Nonempty) : AllValues dom D := by
  intro x hx y
  let P : tests dom D →ₗ[ℝ] Plane :=
    vectorEquiv.symm.toLinearEquiv.toLinearMap.comp (evaluation x (subset_closure hx))
  have hp (u : tests dom D) : field u x = P u := field_eq u x
  have hy : y ∈ P.range := by
    apply (FlowAnalysis.Separation.mem_iff_all_annihilators_vanish P.range
      P.range.closed_of_finiteDimensional y).mpr
    intro L hL
    exact point_annihilator dom hD hsub hne hx L
      (fun u => hL _ ⟨u,(hp u).symm⟩) y
  obtain ⟨u,hu⟩ := hy
  exact ⟨u,(hp u).trans hu⟩

end Planar.Interior.Tests
