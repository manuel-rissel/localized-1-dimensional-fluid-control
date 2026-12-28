module
public import SingleControl.FoldBoundaryPatch
public import SingleControl.FoldPoleLimitDistinct

/-! # Excluding the finitely many stream values of interior collisions -/

@[expose] public noncomputable section
namespace SingleControl.Fold
open Set Filter LocalizedBoundary LocalizedBoundary.Spatial Planar.ArcControl
open SingleControl.Separate SingleControl.Tied
open scoped ContDiff Topology

variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p : Densities c} {dom : Domain Ω Γ}
  {ι : Type} [Fintype ι] {F : Family dom p ι} {Q : Placement F}
  {x : Plane} {C : ι → ℝ}
local notation "Ψ" => Switched.Stream.ψ (normalStream dom p)

/-- Stream values of a possible collision measured in any of the images. -/
def exceptions (F : Family dom p ι) (C : ι → ℝ) : Set ℝ :=
  range fun k : ι × ι × ι =>
    F.e k.1 * (F.e k.2.1 * ((C k.2.1 + C k.2.2)/2 - C k.2.1)) + C k.1

theorem exceptions_finite (F : Family dom p ι) (C : ι → ℝ) : (exceptions F C).Finite :=
  finite_range _

theorem Room.closed_cover (r : Room Q) (hcover : Ω ⊆ ⋃ i, (Q.S i).act '' closure r.D) :
    closure Ω ⊆ ⋃ i, (Q.S i).act '' closure r.D := by
  apply closure_minimal hcover
  exact isClosed_iUnion_of_finite fun i => (Q.S i).homeo.isClosedMap _ isClosed_closure

theorem Room.back (r : Room Q)
    (hΨ : ∀ i x, x ∈ r.D → Ψ ((Q.S i).act x) = F.e i * Ψ x + C i)
    (i : ι) (hx : x ∈ closure r.D) :
    F.e i * (Ψ ((Q.S i).act x) - C i) = Ψ x := by
  rw [r.stream_closed hΨ i x hx,add_sub_cancel_right,← mul_assoc]
  rcases F.orient i with h|h <;> simp [h]

theorem Room.exceptional (r : Room Q)
    (hΨ : ∀ i x, x ∈ r.D → Ψ ((Q.S i).act x) = F.e i * Ψ x + C i)
    (hpair : ∀ x ∈ frontier r.D, ∀ i, (Q.S i).act x ∈ Ω →
      ∃ j, F.e j ≠ F.e i ∧ (Q.S j).act x = (Q.S i).act x)
    (hx : x ∈ frontier r.D) (k : ι) (hk : (Q.S k).act x ∈ Ω) (i : ι) :
    Ψ ((Q.S i).act x) ∈ exceptions F C := by
  obtain ⟨j,hj,h⟩ := hpair x hx k hk
  have he := collision_height r hΨ hx.1 hj.symm h.symm
  refine ⟨(i,k,j),?_⟩
  change F.e i * (F.e k * ((C k + C j)/2 - C k)) + C i = _
  rw [← he,r.back hΨ k hx.1,r.stream_closed hΨ i x hx.1]

/-- A nonexceptional point has a neighbourhood where no component
boundary point is sent to an interior point by any of the motions. -/
theorem Room.regular_side (r : Room Q)
    (hΨ : ∀ i x, x ∈ r.D → Ψ ((Q.S i).act x) = F.e i * Ψ x + C i)
    (hpair : ∀ x ∈ frontier r.D, ∀ i, (Q.S i).act x ∈ Ω →
      ∃ j, F.e j ≠ F.e i ∧ (Q.S j).act x = (Q.S i).act x)
    (hx : x ∈ frontier r.D) (i : ι) (hi : Ψ ((Q.S i).act x) ∉ exceptions F C) (j : ι) :
    (Q.S j).act x ∈ frontier Ω ∧ (∀ᶠ y in 𝓝 x, (Q.S j).act y ∈ Ω ↔ y ∈ r.D) := by
  have hw : (Q.S j).act x ∈ frontier Ω :=
    ⟨(r.maps j).closure (Q.S j).cont hx.1,
      fun h => hi (r.exceptional hΨ hpair hx j (interior_subset h) i)⟩
  refine ⟨hw,r.local_side hx.1 j hw ?_⟩
  have h := ((normalStream dom p).smooth.continuous.comp (Q.S i).cont).tendsto x
  filter_upwards [h.eventually ((exceptions_finite F C).isClosed.isOpen_compl.eventually_mem hi)]
    with y hy
  exact fun h' h'' => hy (r.exceptional hΨ hpair h' j h'' i)

end SingleControl.Fold
