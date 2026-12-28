module
public import SingleControl.Theorems.WeakNeumannPhysical

/-! # Reconstruction with the L² normal trace on a curved wall -/

@[expose] public noncomputable section
namespace SingleControl.Theorems.WeakNeumann
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SobolevSpace SobolevSpace.GraphSpace Planar.Interior
open scoped Sobolev Topology InnerProductSpace ContDiff

variable {Ω Γ : Set Plane} {dom : Domain Ω Γ} {G : WallGeometry Ω}
  {B : H¹(region Ω) →L[ℝ] WallL2} {q : WallL2} {u : H1 Ω} {v : Fin 2 → H¹(region Ω)}

/-- Prescribing the normal trace in the Green formula for every H¹
test. The Jacobian of the angular coordinate is explicit. -/
def Prescribes (dom : Domain Ω Γ) (G : WallGeometry Ω)
    (B : H¹(region Ω) →L[ℝ] WallL2) (q : WallL2) (u : H1 Ω) : Prop :=
  ∀ z : H¹(region Ω), normal dom (u.val 0) z =
    ∫ t, G.speed t * q t * B z t ∂angularMeasure

/-- The scalar variational equation with the actual wall integral. -/
def Neumann (dom : Domain Ω Γ) (G : WallGeometry Ω)
    (B : H¹(region Ω) →L[ℝ] WallL2) (q : WallL2) (p : H¹(region Ω)) : Prop :=
  (∫ x in region Ω, wkpBaseCoordinateCLM p x) = 0 ∧
    ∀ z : H¹(region Ω), ⟪grad dom p,grad dom z⟫_ℝ =
      ∫ t, G.speed t * q t * B z t ∂angularMeasure

theorem Prescribes.iff_normal (h : Prescribes dom G B q u) (w : H1 Ω) :
    Prescribes dom G B q w ↔ normal dom (w.val 0) = normal dom (u.val 0) := by
  constructor
  · intro hw
    exact ContinuousLinearMap.ext fun z => (hw z).trans (h z).symm
  intro he z
  rw [he,h z]

theorem Prescribes.iff_solves (h : Prescribes dom G B q u) (p : H¹(region Ω)) :
    Neumann dom G B q p ↔ Solves dom (normal dom (u.val 0)) p := by
  exact ⟨fun hp => ⟨hp.1,fun z => (hp.2 z).trans (h z).symm⟩,
    fun hp => ⟨hp.normalized,fun z => (hp.green z).trans (h z)⟩⟩

/-- Lemma 3.1 and the Appendix Neumann argument for every solenoidal
H¹ field. The wall and the scalar trace operator are chosen once for the
domain. The datum is obtained by taking the actual traces of the field's
two components and projecting onto the outward unit normal. -/
theorem physical_neumann (dom : Domain Ω Γ) :
    ∃ (G : WallGeometry Ω) (B : H¹(region Ω) →L[ℝ] WallL2),
      WallFlux Ω G.γ ∧ IsTrace dom G B ∧
      ∀ u : H1 Ω, DriftCompare.Sol (u.val 0) →
        ∃ (v : Fin 2 → H¹(region Ω)) (q : WallL2),
          Components dom u v ∧ Outward G B v q ∧
          (∫ t, G.speed t * q t ∂angularMeasure) = 0 ∧ Prescribes dom G B q u ∧
          ∃ p : H¹(region Ω), Neumann dom G B q p ∧
            (∀ r, Neumann dom G B q r → r = p) ∧ DriftCompare.Sol (grad dom p) ∧
            ∃ U : H1 Ω, U.val 0 = grad dom p ∧ curlJet Ω U.val = 0 ∧
              Prescribes dom G B q U ∧ u = U + dom.tangent (curlJet Ω u.val) ∧
              ∀ w : Scalar Ω, ∀ a : H1 Ω,
                Prescribes dom G B q a ∧ IsCurl a w ↔ a = U + dom.tangent w := by
  obtain ⟨G,hG⟩ := wallGeometry_flux dom
  obtain ⟨B,hB⟩ := trace_exists dom G hG
  refine ⟨G,B,hG,hB,?_⟩
  intro u hu
  obtain ⟨v,hv⟩ := components dom u
  obtain ⟨q,hq⟩ := outward_exists G B v
  have hg : Prescribes dom G B q u := hq.green hG hB hv hu
  obtain ⟨_,p,hp,hr,hs,U,hU,hc,hn,he,hw⟩ := lemma_3_1 dom u hu
  refine ⟨v,q,hv,hq,hq.total hG hB hv hu,hg,p,(hg.iff_solves p).mpr hp,
    fun r h => hr r ((hg.iff_solves r).mp h),hs,U,hU,hc,(hg.iff_normal U).mpr hn,
    he,fun w a => ?_⟩
  rw [hg.iff_normal a,hw w a]

end SingleControl.Theorems.WeakNeumann
