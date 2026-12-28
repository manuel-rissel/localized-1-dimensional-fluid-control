module
public import SingleControl.AppendixEstimatesIdentity
public import SingleControl.ConeBalance
public import Boundary.SpectralGradient
public import Boundary.AtlasValue
public import Boundary.ThinVelocity

/-! Dirichlet H¹₀ in the gradient norm and its true Hilbert dual. -/

@[expose] public noncomputable section
namespace SingleControl.AppendixEstimates.Wall
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open PDE.Analysis.Evolution
open scoped Topology Interval InnerProductSpace ENNReal
variable {Ω Γ : Set Plane}

local instance : CompleteSpace (gradientSpace Ω) :=
  (show IsClosed (gradientSpace Ω : Set (H Ω)) from
    (testGrad Ω).range.isClosed_topologicalClosure).completeSpace_coe

theorem embedding (dom : Domain Ω Γ) :
    ∃ T : gradientSpace Ω →L[ℝ] Scalar Ω, IsCompactOperator T ∧
      DenseRange T ∧ ∀ x : gradientSpace Ω, DirichletGraph (T x) x.val := by
  obtain ⟨T,hT,hc⟩ := compact_inverse (testGrad Ω) (TestSpace Ω).subtypeₗᵢ
    (compact_test_image dom.isOpen dom.bounded)
  refine ⟨T,hc,?_,?_⟩
  · apply (testSpace_dense dom.isOpen).mono
    rintro _ ⟨x,rfl⟩
    exact ⟨_,hT x⟩
  · intro x
    obtain ⟨w,hw,hw'⟩ := mem_closure_iff_seq_limit.mp (completed_dense (testGrad Ω) x)
    choose q hq using hw
    rw [← (funext hq : (fun n => completed (testGrad Ω) (q n)) = w)] at hw'
    exact ⟨q,(T.continuous.continuousAt.tendsto.comp hw').congr (fun n => hT (q n)),
      (gradientSpace Ω).subtypeL.continuous.continuousAt.tendsto.comp hw'⟩

def triple (dom : Domain Ω Γ) : GelfandTriple (V := ↥(gradientSpace Ω)) (H := Scalar Ω) where
  inclusion := (embedding dom).choose
  denseRange := (embedding dom).choose_spec.2.1
  injective := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    have he := (embedding dom).choose_spec.2.2 x
    rw [hx] at he
    exact Subtype.ext he.zero_gradient

theorem triple_compact (dom : Domain Ω Γ) : IsCompactOperator (triple dom).inclusion :=
  (embedding dom).choose_spec.1

theorem graph (dom : Domain Ω Γ) (x : gradientSpace Ω) :
    DirichletGraph ((triple dom).inclusion x) x.val :=
  (embedding dom).choose_spec.2.2 x

abbrev Negative (Ω : Set Plane) := StrongDual ℝ (gradientSpace Ω)

def grad (Ω : Set Plane) : Negative Ω →L[ℝ] gradientSpace Ω :=
  -(InnerProductSpace.toDual ℝ (gradientSpace Ω)).symm.toContinuousLinearEquiv.toContinuousLinearMap

def biot (Ω : Set Plane) : Negative Ω →L[ℝ] H Ω :=
  (turnField Ω).comp ((gradientSpace Ω).subtypeL.comp (grad Ω))

theorem biot_norm (f : Negative Ω) : ‖biot Ω f‖ = ‖f‖ := by
  change ‖turnField Ω (grad Ω f).val‖ = _
  rw [turnField_norm]
  change ‖-(InnerProductSpace.toDual ℝ (gradientSpace Ω)).symm f‖ = _
  rw [norm_neg,LinearIsometryEquiv.norm_map]

theorem dirichlet (dom : Domain Ω Γ) (f : Negative Ω) :
    ∃ ψ : Scalar Ω, DirichletGraph ψ (grad Ω f).val ∧
      ∀ r : gradientSpace Ω, ⟪(grad Ω f).val,r.val⟫_ℝ = -f r := by
  refine ⟨_,graph dom (grad Ω f),fun r => ?_⟩
  change ⟪-(InnerProductSpace.toDual ℝ (gradientSpace Ω)).symm f,r⟫_ℝ = _
  rw [inner_neg_left,InnerProductSpace.toDual_symm_apply]

theorem biot_scalar (dom : Domain Ω Γ) (f : Scalar Ω) :
    biot Ω ((triple dom).pivotToDual f) = curlVelocity dom f := by
  let L := (triple dom).pivotToDual f
  obtain ⟨ψ,hψ,he⟩ := dirichlet dom L
  obtain ⟨p,V,hp,hV⟩ := Cone.Rough.poisson_velocity dom (reconstruction dom.curl_bijective f)
  rw [curl_reconstruction] at hp
  have hv : grad Ω L = ⟨V,hp.graph.mem_gradientSpace⟩ := by
    apply ext_inner_right ℝ
    intro r
    change ⟪(grad Ω L).val,r.val⟫_ℝ = ⟪V,r.val⟫_ℝ
    rw [he,real_inner_comm r.val V,(graph dom r).energy_test hp]
    exact congrArg Neg.neg (real_inner_comm ((triple dom).inclusion r) f)
  change turnField Ω (grad Ω L).val = val Ω (reconstruction dom.curl_bijective f)
  rw [hv,hV]

end SingleControl.AppendixEstimates.Wall
