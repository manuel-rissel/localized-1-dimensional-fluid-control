module
public import SingleControl.TorusStressConvection

/-! # The four scalar moments on an embedded periodic disk -/

@[expose] public noncomputable section
namespace SingleControl.TorusStress
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open FlowAnalysis ControlFoundations Planar.TorusCriterion
open Planar.FourierControl hiding disk Supported
open RealSmoothSobolev (SmoothField realize)
open PhysicalPhaseSpace (solenoidalFields)
open TorusSobolev (Sobolev)
open ControlFoundations.SmoothCurlSeparation (lifted realize_mem_lifted closed_lifted)
open Planar.Interior Shifts Moments WallEvolution
open LocalTorusForcing (toTorus)
open TwoDisk (Supported conv)
open scoped Topology ContDiff InnerProductSpace
attribute [local irreducible] TorusSobolev.HasOrder
variable {D O : Set Spatial.Plane} {z : Spatial.Plane} {r : ℝ}
  {u : Spatial.Plane → Spatial.Plane} {A : Submodule ℝ H1}
  {m : ℕ} {E : Submodule ℝ (Sobolev (m:ℝ))}

open FlowAnalysis.KillingRigidity (localTests)
open InteriorBridge (stressCurl)

/-- The inverse image of the closed velocity space under the periodic
Biot–Savart operator on zero extensions from the disk. -/
def admissible (h : Flat D) (hm : m ≤ 1) (E : Submodule ℝ (Sobolev (m:ℝ))) :
    Submodule ℝ (Scalar D) :=
  (lifted E hm).comap (recoverL2 h).toLinearMap

theorem closed_admissible (h : Flat D) (hm : m ≤ 1) (hc : IsClosed (E : Set (Sobolev (m:ℝ)))) :
    IsClosed (admissible h hm E : Set (Scalar D)) :=
  (closed_lifted hc hm).preimage (recoverL2 h).continuous

def Stresses (M : Submodule ℝ (Scalar D)) : Prop :=
  ∀ a b d : localTests D, testMap D D (stressCurl a b d) ∈ M

def MomentsZero (M : Submodule ℝ (Scalar D)) : Prop :=
  ∀ f ∈ TestSpace D, (∀ p : Four, (∫ x in D, p.eval x * f x) = 0) → f ∈ M

def Polynomials (M : Submodule ℝ (Scalar D)) : Prop :=
  ∀ ψ ∈ Mᗮ, ∃ p : Four, ⇑ψ =ᵐ[volume.restrict D] p.eval

def source (h : Flat D) (A : Submodule ℝ H1) := A.comap (pull h).toLinearMap

theorem lift_iff (h : Flat D) (hm : m ≤ 1) {Γ : Set Spatial.Plane} (dom : Domain D Γ)
    (f : Scalar D) :
    f ∈ admissible h hm E ↔ ∃ v ∈ source h (lifted E hm), curl D v = f := by
  rw [admissible,Submodule.mem_comap,ContinuousLinearMap.coe_coe]
  constructor
  · intro hf
    obtain ⟨v,hv⟩ := dom.curl_bijective.2 f
    refine ⟨v,?_,hv⟩
    rw [source,Submodule.mem_comap,ContinuousLinearMap.coe_coe,pull,
      ContinuousLinearMap.comp_apply,hv]
    exact hf
  · rintro ⟨v,hv,rfl⟩
    rw [source,Submodule.mem_comap,ContinuousLinearMap.coe_coe,pull,
      ContinuousLinearMap.comp_apply] at hv
    exact hv

variable {Γ : Set Spatial.Plane}

theorem stresses_iff (h : Flat D) (hm : m ≤ 1) (dom : Domain D Γ) :
    Stresses (admissible h hm E) ↔ InteriorBridge.AllStresses (source h (lifted E hm)) D := by
  unfold Stresses InteriorBridge.AllStresses
  simp only [lift_iff h hm dom]

theorem moments_iff (h : Flat D) (hm : m ≤ 1) (dom : Domain D Γ) :
    MomentsZero (admissible h hm E) ↔ LocalCurls (source h (lifted E hm)) D := by
  constructor
  · rintro ha f ⟨g,hg,_⟩ hf
    exact (lift_iff h hm dom f).mp (ha f ⟨g,hg⟩ hf)
  · rintro ha f ⟨g,hg⟩ hf
    exact (lift_iff h hm dom f).mpr (ha f ⟨g,hg,hg.2.2.1⟩ hf)

theorem orthogonal_iff (h : Flat D) (hm : m ≤ 1) (dom : Domain D Γ) (ψ : Scalar D) :
    ψ ∈ (admissible h hm E)ᗮ ↔ CurlOrthogonal (source h (lifted E hm)) ψ := by
  rw [Submodule.mem_orthogonal']
  constructor
  · exact fun ha v hv => ha _ ((lift_iff h hm dom _).mpr ⟨v,hv,rfl⟩)
  intro ha f hf
  obtain ⟨v,hv,rfl⟩ := (lift_iff h hm dom _).mp hf
  exact ha v hv

theorem polynomial_iff (h : Flat D) (hm : m ≤ 1) (dom : Domain D Γ) :
    Polynomials (admissible h hm E) ↔ InteriorBridge.Polynomials (source h (lifted E hm)) D := by
  constructor
  · intro ha ψ hψ
    obtain ⟨p,hp⟩ := ha ψ ((orthogonal_iff h hm dom ψ).mpr hψ)
    exact ⟨p,hp.mono fun _ he _ => he⟩
  intro ha ψ hψ
  obtain ⟨p,hp⟩ := ha ψ ((orthogonal_iff h hm dom ψ).mp hψ)
  refine ⟨p,?_⟩
  filter_upwards [hp,ae_restrict_mem dom.isOpen.measurableSet] with x hx hi using hx hi

end SingleControl.TorusStress
