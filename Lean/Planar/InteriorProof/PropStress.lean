module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.InteriorProof.PropRigidity
public import Planar.InteriorProof.PropPatch

/-!
# From localized stresses to all four-moment curls

Use the inverse curl and separation on the actual H¹ velocity space to
pass from the two stress derivatives to the local curl condition.
-/

@[expose] public section
noncomputable section
namespace Planar.Interior
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open FlowAnalysis.KillingRigidity hiding Plane
open scoped Topology ContDiff InnerProductSpace
variable {Ω Γ D : Set Plane} {E : Submodule ℝ (X Ω)}

namespace Moments

def testLp (Ω : Set Plane) (f : localTests D) : Scalar Ω :=
  ((f : SchwartzMap Plane ℝ).continuous.memLp_of_hasCompactSupport
    (μ := volume.restrict Ω) (p := 2) f.property.1).toLp _

theorem testLp_ae (Ω : Set Plane) (f : localTests D) :
    ⇑(testLp Ω f) =ᵐ[volume.restrict Ω] (f : SchwartzMap Plane ℝ) :=
  MemLp.coeFn_toLp _

def testMap (Ω D : Set Plane) : localTests D →ₗ[ℝ] Scalar Ω where
  toFun f := testLp Ω f
  map_add' f g := by
    apply Lp.ext
    refine (testLp_ae Ω (f+g)).trans ?_
    exact ((testLp_ae Ω f).add (testLp_ae Ω g)).symm.trans
      (Lp.coeFn_add (testLp Ω f) (testLp Ω g)).symm
  map_smul' c f := by
    apply Lp.ext
    refine (testLp_ae Ω (c • f)).trans ?_
    refine EventuallyEq.trans ?_ (Lp.coeFn_smul c (testLp Ω f)).symm
    filter_upwards [testLp_ae Ω f] with x hx
    exact congrArg (c • ·) hx.symm

/-- The mixed derivative and the difference of the two pure second derivatives. -/
def mixed (f : localTests D) : localTests D :=
  testDerivative D (0,1) (testDerivative D (1,0) f)

def diagonal (f : localTests D) : localTests D :=
  testDerivative D (1,0) (testDerivative D (1,0) f) -
    testDerivative D (0,1) (testDerivative D (0,1) f)

theorem four_pairing (hsub : D ⊆ Ω) {L : Scalar Ω →ₗ[ℝ] ℝ}
    {p : Four} (h : ∀ φ : localTests D, L (testMap Ω D φ) =
      ∫ x, p.eval x * (φ : SchwartzMap Plane ℝ) x)
    (f : Scalar Ω) (hf : f ∈ patchTests Ω D) :
    L f = ∫ x in Ω, p.eval x * f x := by
  obtain ⟨g,hg,hs⟩ := hf
  let φ : localTests D := testOfSmoothCompact hg.1 hg.2.1 hs
  have he : testMap Ω D φ = f := Lp.ext ((testLp_ae Ω φ).trans hg.2.2.2)
  rw [← he,h]
  change (∫ x, p.eval x * g x) = _
  have hz (x : Plane) (hx : x ∉ Ω) : p.eval x * g x = 0 := by
    rw [image_eq_zero_of_notMem_tsupport (show x ∉ tsupport g from fun h => hx (hsub (hs h))),mul_zero]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  apply integral_congr_ae
  filter_upwards [testLp_ae Ω φ] with x hx
  exact congrArg (p.eval x * ·) hx.symm

end Moments
open Moments

def PatchStresses (E : Submodule ℝ (X Ω)) (D : Set Plane) : Prop :=
  ∀ f : localTests D, (∃ v ∈ E, curl Ω v = testMap Ω D (mixed f)) ∧
    (∃ v ∈ E, curl Ω v = testMap Ω D (diagonal f))

theorem localCurls_of_stresses (dom : Domain Ω Γ) (hD : IsOpen D)
    (hconn : IsPreconnected D) (hne : D.Nonempty) (hsub : D ⊆ Ω)
    (hc : IsClosed (E : Set (X Ω))) (h : PatchStresses E D) : LocalCurls E D := by
  intro f hf hm
  let K := reconstruction dom.curl_bijective
  refine ⟨K f,?_,curl_reconstruction _ _⟩
  apply (FlowAnalysis.Separation.mem_iff_all_annihilators_vanish E hc (K f)).mpr
  intro L hL
  let A := L.toLinearMap.comp K.toLinearMap
  let T : TestFunctional D := A.comp (testMap Ω D)
  have aux (φ : localTests D) (hφ : ∃ v ∈ E, curl Ω v = testMap Ω D φ) : T φ = 0 := by
    obtain ⟨v,hv,hv'⟩ := hφ
    change L (reconstruction dom.curl_bijective (testMap Ω D φ)) = 0
    rw [← hv',reconstruction_curl,hL _ hv]
  have hmix : distributionDerivative (1,0) (distributionDerivative (0,1) T) = 0 := by
    apply LinearMap.ext
    intro φ
    rw [distributionDerivative_apply,distributionDerivative_apply,neg_neg]
    exact aux _ (h φ).1
  have hdiag : distributionDerivative (1,0) (distributionDerivative (1,0) T) =
      distributionDerivative (0,1) (distributionDerivative (0,1) T) := by
    apply LinearMap.ext
    intro φ
    have he := aux _ (h φ).2
    rw [Moments.diagonal,map_sub,sub_eq_zero] at he
    simpa only [distributionDerivative_apply,neg_neg] using he
  obtain ⟨p,hp⟩ := four_representation hD hconn hne T hmix hdiag
  exact (four_pairing (L := A) hsub hp f hf).trans (hm p)

end Planar.Interior
