module
public import Planar.TwoDisk.Moments

/-! # The three formulations of the local stress condition in a bounded domain -/

@[expose] public noncomputable section
namespace SingleControl.InteriorBridge
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar.Interior Shifts Moments WallEvolution
open FlowAnalysis.KillingRigidity hiding Plane
open scoped Topology InnerProductSpace ContDiff

variable {Ω Γ D : Set Plane} {E : Submodule ℝ (X Ω)}

/-- Curl of the divergence of the symmetric matrix with entries (a,b,b,d).
Projection onto tangent solenoidal velocities preserves this curl. -/
def stressCurl (a b d : localTests D) : localTests D :=
  testDerivative D (1,0) (testDerivative D (1,0) b + testDerivative D (0,1) d) -
    testDerivative D (0,1) (testDerivative D (1,0) a + testDerivative D (0,1) b)

theorem stressCurl_eq (a b d : localTests D) :
    stressCurl a b d = mixed (d-a) + Moments.diagonal b := by
  rw [stressCurl,map_add,map_add,test_derivatives_commute D d]
  unfold mixed Moments.diagonal
  rw [map_sub,map_sub]
  abel

/-- Each of the three independent entries may be any local test. -/
def AllStresses (E : Submodule ℝ (X Ω)) (D : Set Plane) : Prop :=
  ∀ a b d : localTests D, ∃ v ∈ E, curl Ω v = testMap Ω D (stressCurl a b d)

theorem stresses_iff : AllStresses E D ↔ PatchStresses E D := by
  constructor
  · intro h f
    constructor
    · simpa only [stressCurl_eq,sub_zero,Moments.diagonal,map_zero,zero_sub,neg_zero,add_zero]
        using h 0 0 f
    · simpa only [stressCurl_eq,sub_zero,mixed,map_zero,zero_add] using h 0 f 0
  intro h a b d
  obtain ⟨u,hu,he⟩ := (h (d-a)).1
  obtain ⟨v,hv,hf⟩ := (h b).2
  exact ⟨u+v,E.add_mem hu hv,by rw [map_add,he,hf,stressCurl_eq,map_add]⟩

/-- Polynomial representatives of all scalar annihilators on the given disk. -/
def Polynomials (E : Submodule ℝ (X Ω)) (D : Set Plane) : Prop :=
  ∀ ψ : Scalar Ω, CurlOrthogonal E ψ →
    ∃ p : Four, ∀ᵐ x ∂volume.restrict Ω, x ∈ D → ψ x = p.eval x

theorem polynomial_iff (dom : Domain Ω Γ) (hD : IsOpen D) (hne : D.Nonempty)
    (hsub : D ⊆ Ω) (hc : IsClosed (E : Set (X Ω))) :
    LocalCurls E D ↔ Polynomials E D := by
  constructor
  · intro h ψ hψ
    obtain ⟨p,hp⟩ := local_polynomial dom hD hsub hne h hψ
    refine ⟨p,?_⟩
    filter_upwards [patch_ae hD hsub hp,p.coe_scalar dom] with x hx he
    exact fun hxD => (hx hxD).trans he
  intro h f hf hm
  let k := reconstruction dom.curl_bijective f
  have hk : curl Ω k = f := curl_reconstruction _ _
  refine ⟨k,?_,hk⟩
  apply (FlowAnalysis.Separation.mem_iff_all_annihilators_vanish E hc _).mpr
  intro L hL
  obtain ⟨ψ,hψ⟩ := dual_by_curl dom L
  obtain ⟨p,hp⟩ := h ψ (fun v hv => (hψ v).symm.trans (hL v hv))
  have hh : ∀ᵐ x ∂volume.restrict Ω, x ∈ D → ψ x = p.scalar dom x := by
    filter_upwards [hp,p.coe_scalar dom] with x hx he
    exact fun hxD => (hx hxD).trans he.symm
  rw [hψ,hk,pair_on_patch hh hf,← hk,← pairing_eq (p.coe_scalar dom),pairing,hk,hm]

/-- Lemma 6.1 simultaneously for the identity and the inclusion in energy.
Closedness is required only in the original velocity topology. -/
theorem local_stresses (dom : Domain Ω Γ) {z : Plane} {r : ℝ} (hr : 0 < r)
    (hs : disk z r ⊆ Ω) {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (j : X Ω →L[ℝ] V) {A : Submodule ℝ V} (hc : IsClosed (A : Set V)) :
    let U := A.comap j.toLinearMap
    let B := disk z r
    (LocalConvections U B ↔ AllStresses U B) ∧
      (AllStresses U B ↔ LocalCurls U B) ∧ (LocalCurls U B ↔ Polynomials U B) := by
  let U := A.comap j.toLinearMap
  have hu : IsClosed (U : Set (X Ω)) := hc.preimage j.continuous
  have ho := disk_open z r
  have hn := disk_nonempty z hr
  have h₁ := TwoDisk.lemma_6_1 dom hr hs hu
  have h₂ : AllStresses U (disk z r) ↔ LocalCurls U (disk z r) := by
    rw [stresses_iff]
    exact ⟨localCurls_of_stresses dom ho (disk_preconnected z r) hn hs hu,
      fun h => ((TwoDisk.local_iff_patch hr).mp (h₁.mpr h)).interactions.stresses ho⟩
  exact ⟨h₁.trans h₂.symm,h₂,polynomial_iff dom ho hn hs hu⟩

end SingleControl.InteriorBridge
