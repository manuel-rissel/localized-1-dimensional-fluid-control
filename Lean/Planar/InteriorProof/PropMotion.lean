module

public import Planar.InteriorProof.PropTransport
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-!
# Moving the initial patch by two short flow segments

The derivative of the two-parameter endpoint map has the two given
velocities as columns. The inverse function theorem makes each invariant
class relatively open. Reversibility and connectedness then imply that
every point is in the same class.
-/

@[expose] public section
noncomputable section
namespace Planar.Interior
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology ContDiff InnerProductSpace

variable {Ω Γ D : Set Plane} {E : Submodule ℝ (X Ω)}

/-- Physical point flow and the corresponding group of vorticities. Only
values of the flow within Ω are relevant. -/
structure InteriorMotion (Ω D : Set Plane) where
  ev : VorticityEvolution Ω D
  φ : ℝ → Plane → Plane
  init : ∀ x ∈ Ω, φ 0 x = x
  maps : ∀ t, MapsTo (φ t) Ω Ω
  inverse : ∀ t, LeftInvOn (φ (-t)) (φ t) Ω
  cont : ∀ t, ContinuousOn (φ t) Ω
  tests : ∀ t, ∀ B : Set Plane, IsOpen B → B ⊆ Ω → ev.Carries t B (φ t '' B)

namespace InteriorMotion
variable (m : InteriorMotion Ω D)

def Tangent (x u : Plane) : Prop :=
  ∃ L : ℝ × Plane →L[ℝ] Plane,
    HasStrictFDerivAt (fun z : ℝ × Plane => m.φ z.1 z.2) L (0,x) ∧
      ∀ a v, L (a,v) = a • u + v

def Allows (E : Submodule ℝ (X Ω)) : Prop :=
  m.ev.Invariant E ∧ m.ev.AnalyticResponse

theorem image_subset (t : ℝ) {B : Set Plane} (hB : B ⊆ Ω) : m.φ t '' B ⊆ Ω :=
  image_subset_iff.mpr fun _ hx => m.maps t (hB hx)

theorem image_open (hΩ : IsOpen Ω) (t : ℝ) {B : Set Plane} (ho : IsOpen B) (hB : B ⊆ Ω) :
    IsOpen (m.φ t '' B) := by
  have eq : m.φ t '' B = Ω ∩ (m.φ (-t) ⁻¹' B) := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨m.maps t (hB hx),show m.φ (-t) (m.φ t x) ∈ B by rwa [m.inverse t (hB hx)]⟩
    · rintro ⟨hy,hx⟩
      exact ⟨_,hx,by simpa using m.inverse (-t) hy⟩
  rw [eq]
  exact (m.cont (-t)).isOpen_inter_preimage hΩ ho

/-- Columns of the strict derivative of (s,t) ↦ Φʸ(t,Φˣ(s,x)). -/
theorem two_derivative {n : InteriorMotion Ω D} {x u v : Plane} (hx : x ∈ Ω)
    (hu : m.Tangent x u) (hv : n.Tangent x v) :
    ∃ L : Plane →L[ℝ] Plane,
      HasStrictFDerivAt (fun st : Plane => n.φ st.2 (m.φ st.1 x)) L 0 ∧
      ∀ s t : ℝ, L (s,t) = s • u + t • v := by
  obtain ⟨A,hA,ha⟩ := hu
  obtain ⟨B,hB,hb⟩ := hv
  have h₁ : HasStrictFDerivAt (@Prod.fst ℝ ℝ) (ContinuousLinearMap.fst ℝ ℝ ℝ) 0 :=
    hasStrictFDerivAt_fst
  have h₂ : HasStrictFDerivAt (@Prod.snd ℝ ℝ) (ContinuousLinearMap.snd ℝ ℝ ℝ) 0 :=
    hasStrictFDerivAt_snd
  have hconst : HasStrictFDerivAt (fun _ : Plane => x) (0 : Plane →L[ℝ] Plane) 0 :=
    hasStrictFDerivAt_const _ _
  have hinner := hA.comp (0 : Plane) (h₁.prodMk hconst)
  have hB' : HasStrictFDerivAt (fun z : ℝ × Plane => n.φ z.1 z.2) B
      ((0 : Plane).2, m.φ (0 : Plane).1 x) := by
    simpa only [Prod.fst_zero,Prod.snd_zero,m.init _ hx] using hB
  refine ⟨_,hB'.comp (0 : Plane) (h₂.prodMk hinner),?_⟩
  intro s t
  change B (t,A (s,0)) = _
  rw [hb,ha,add_zero,add_comm]

theorem two_neighborhood {n : InteriorMotion Ω D} {x u v : Plane} (hx : x ∈ Ω)
    (hu : m.Tangent x u) (hv : n.Tangent x v)
    (hspan : ∀ z : Plane, ∃ a b : ℝ, a • u + b • v = z) :
    range (fun st : Plane => n.φ st.2 (m.φ st.1 x)) ∈ 𝓝 x := by
  obtain ⟨L,hL,he⟩ := m.two_derivative hx hu hv
  have onto : L.toLinearMap.range = ⊤ := by
    apply eq_top_iff.mpr
    intro z _
    obtain ⟨a,b,rfl⟩ := hspan z
    exact ⟨(a,b),he a b⟩
  have h := hL.map_nhds_eq_of_surj onto
  change map _ _ = 𝓝 (n.φ 0 (m.φ 0 x)) at h
  rw [m.init x hx,n.init x hx] at h
  rw [← h]
  exact range_mem_map

end InteriorMotion

/-- Pointwise spanning by fields with the requisite linearised and
transport evolution. -/
def FlowData (E : Submodule ℝ (X Ω)) (D : Set Plane) : Prop :=
  ∀ x ∈ Ω, ∃ (m n : InteriorMotion Ω D) (u v : Plane), m.Allows E ∧ n.Allows E ∧
    m.Tangent x u ∧ n.Tangent x v ∧ ∀ z : Plane, ∃ a b : ℝ, a • u + b • v = z

theorem FlowData.of_values
    (h : ∀ x ∈ Ω, ∀ u : Plane, ∃ m : InteriorMotion Ω D, m.Allows E ∧ m.Tangent x u) :
    FlowData E D := by
  intro x hx
  obtain ⟨m,hm,hu⟩ := h x hx (1,0)
  obtain ⟨n,hn,hv⟩ := h x hx (0,1)
  refine ⟨m,n,(1,0),(0,1),hm,hn,hu,hv,fun z => ⟨z.1,z.2,?_⟩⟩
  ext <;> simp

/-- Any region invariant under all such flows is open. -/
theorem FlowData.open_invariant (h : FlowData E D) {U : Set Plane} (hs : U ⊆ Ω)
    (hinv : ∀ m : InteriorMotion Ω D, m.Allows E → ∀ t, MapsTo (m.φ t) U U) :
    IsOpen U := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  obtain ⟨m,n,u,v,hm,hn,hu,hv,hspan⟩ := h x (hs hx)
  apply mem_of_superset (m.two_neighborhood (hs hx) hu hv hspan)
  rintro _ ⟨st,rfl⟩
  exact hinv n hn st.2 (hinv m hm st.1 hx)

/-- Propagation from a nonempty open patch by reversible segments. -/
theorem FlowData.full_of_invariant (h : FlowData E D) (dom : Domain Ω Γ)
    {U : Set Plane} (hs : U ⊆ Ω) (hne : U.Nonempty)
    (hinv : ∀ m : InteriorMotion Ω D, m.Allows E → ∀ t, MapsTo (m.φ t) U U) :
    Ω ⊆ U := by
  have ho := h.open_invariant hs hinv
  have hc : IsOpen (Ω \ U) := by
    refine h.open_invariant sdiff_subset ?_
    intro m hm t x hx
    refine ⟨m.maps t hx.1,fun hy => hx.2 ?_⟩
    have hz := hinv m hm (-t) hy
    rwa [m.inverse t hx.1] at hz
  let _ := dom.simplyConnected
  have hΩ : IsPreconnected Ω := isPreconnected_iff_preconnectedSpace.mpr inferInstance
  obtain ⟨x,hx⟩ := hne
  refine hΩ.subset_left_of_subset_union ho hc disjoint_sdiff_self_right ?_ ⟨x,hs hx,hx⟩
  intro y hy
  by_cases hh : y ∈ U
  · exact Or.inl hh
  · exact Or.inr ⟨hy,hh⟩

end Planar.Interior
