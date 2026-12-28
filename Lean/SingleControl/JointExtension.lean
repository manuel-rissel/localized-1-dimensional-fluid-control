module
public import SingleControl.JointExtensionInsert
public import SingleControl.JointExtensionRegular
public import SingleControl.ListScaling

/-! # Finite joint availability and local saturation for the standard profile -/

@[expose] public noncomputable section
namespace SingleControl.Reflection
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar.ArcControl SingleControl.Cone.Rough SingleControl.JointWall
open scoped Topology ContDiff InnerProductSpace

variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p : Densities c}
    {dom : Domain Ω Γ} {Y : H Ω} {φ : ℝ → ℝ}


/-- Joint simulation at any positive viscosity follows from individual
simulation at unit viscosity. No disjointness of the original time supports
or independence of the spatial profiles is required. -/
theorem available_list_of_available (hY : ProfileLift p Y) (hφ : Inlet.Trace c φ)
    {n : ℕ} {P : Fin n → ℝ → ℝ} (hP : ∀ j, Inlet.Trace c (P j))
    (hp : ∀ j, Available dom c Y φ (P j)) :
    AvailableList dom c Y φ P := by
  let w := (Cone.Inlet.trace_Lp hφ).toLp φ
  let Q (j) := (Cone.Inlet.trace_Lp (hP j)).toLp (P j)
  have hw : ⇑w =ᵐ[Cone.Inlet.ds c] φ := (Cone.Inlet.trace_Lp hφ).coeFn_toLp
  have hq (j) : ⇑(Q j) =ᵐ[Cone.Inlet.ds c] P j := (Cone.Inlet.trace_Lp (hP j)).coeFn_toLp
  have hs (j) : Joint.Attains dom Y φ w Q {j} := Joint.single hw (hq j) (hp j)
  have h : Joint.Attains dom Y φ w Q Finset.univ := Joint.finite hY hφ hw hs
  exact (h.unit hY hφ hw hq).availableList hY

theorem lists_on_patch (hY : ProfileLift p Y) (hφ : Inlet.Trace c φ)
    {U : Set ℝ} (hi : U ⊆ Ioo 0 c.L)
    (hs : ∀ q : ℝ → ℝ, ContDiff ℝ ∞ q → HasCompactSupport q → tsupport q ⊆ U →
      Available dom c Y φ q)
    (n : ℕ) (P : Fin n → ℝ → ℝ)
    (hp : ∀ j, ContDiff ℝ ∞ (P j) ∧ HasCompactSupport (P j) ∧ tsupport (P j) ⊆ U) :
    AvailableList dom c Y φ P := by
  refine available_list_of_available hY hφ (fun j => ⟨(hp j).1,?_⟩)
    (fun j => hs _ (hp j).1 (hp j).2.1 (hp j).2.2)
  intro y hy
  exact image_eq_zero_of_notMem_tsupport fun h' => hy (hi ((hp _).2.2 h'))

theorem local_lists (h : LocalTraces dom c Y φ) (hY : ProfileLift p Y)
    (hφ : Inlet.Trace c φ) :
    ∃ U : Set ℝ, IsOpen U ∧ U.Nonempty ∧ U ⊆ Ioo 0 c.L ∧
      ∀ (n : ℕ) (P : Fin n → ℝ → ℝ),
        (∀ j, ContDiff ℝ ∞ (P j) ∧ HasCompactSupport (P j) ∧ tsupport (P j) ⊆ U) →
          AvailableList dom c Y φ P := by
  obtain ⟨U,ho,hn,hi,hs⟩ := h
  exact ⟨U,ho,hn,hi,lists_on_patch hY hφ hi hs⟩

theorem RegularTraces.saturation (h : RegularTraces dom p Y φ) (hY : ProfileLift p Y)
    (hφ : Inlet.Trace c φ) : LocalSaturation dom p φ := by
  obtain ⟨a,b,ha,hab,hb,hd,hs⟩ := h
  exact ⟨Y,hY,a,b,ha,hab,hb,hd,lists_on_patch hY hφ (Ioo_subset_Ioo ha.le hb.le) hs⟩

theorem regular_iff_local_saturation (hφ : Inlet.Trace c φ) :
    LocalSaturation dom p φ ↔ ∃ Y : H Ω, ProfileLift p Y ∧ RegularTraces dom p Y φ := by
  constructor
  · rintro ⟨Y,hY,a,b,ha,hab,hb,hd,hL⟩
    exact ⟨Y,hY,a,b,ha,hab,hb,hd,fun q hq hc hs =>
      (hL 1 (fun _ => q) (fun _ => ⟨hq,hc,hs⟩)).single hY⟩
  · rintro ⟨Y,hY,h⟩
    exact h.saturation hY hφ

theorem standard_saturation (dom : Domain Ω Γ) (p : Densities c) :
    LocalSaturation dom p p.u := by
  obtain ⟨Y,hY⟩ := harmonic_lift dom p
  exact (standard_regular dom hY).saturation hY (Inlet.inlet_trace p)

end SingleControl.Reflection
