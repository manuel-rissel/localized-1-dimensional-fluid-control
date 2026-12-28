module
public import SingleControl.FoldPoleLimit
public import SingleControl.FoldEndsInlet

/-! # Stream identities at a coincident image of the common component -/

@[expose] public noncomputable section
namespace SingleControl.Fold
open Set Filter LocalizedBoundary LocalizedBoundary.Spatial Planar.ArcControl
open SingleControl.Separate SingleControl.Tied
open scoped ContDiff Topology

variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p : Densities c} {dom : Domain Ω Γ}
  {ι : Type} [Fintype ι] {F : Family dom p ι} {Q : Placement F}
  {z x : Plane} {G : Plane → ℝ}

variable {C : ι → ℝ}
local notation "Ψ" => Switched.Stream.ψ (normalStream dom p)

theorem Room.stream_closed (r : Room Q)
    (hΨ : ∀ i x, x ∈ r.D → Ψ ((Q.S i).act x) = F.e i * Ψ x + C i)
    (i : ι) (x : Plane) (hx : x ∈ closure r.D) :
    Ψ ((Q.S i).act x) = F.e i * Ψ x + C i := by
  have hc := (normalStream dom p).smooth.continuous
  have he : EqOn (Ψ ∘ (Q.S i).act) (fun y => F.e i * Ψ y + C i) r.D :=
    fun y hy => hΨ i y hy
  exact he.closure (hc.comp (Q.S i).cont) ((continuous_const.mul hc).add continuous_const) hx

theorem Room.stream_arc (r : Room Q)
    (hΨ : ∀ i x, x ∈ r.D → Ψ ((Q.S i).act x) = F.e i * Ψ x + C i) :
    ∀ i s, s ∈ Ioo F.a F.b → (Ψ ∘ c.ξ) (F.e i*s+F.d i) = F.e i*(Ψ ∘ c.ξ) s+C i := by
  intro i s hs
  rw [Function.comp_apply,Function.comp_apply,← Q.point i s hs]
  exact r.stream_closed hΨ i _ (r.attached _ hs)

theorem no_same_sign (r : Room Q)
    (hΨ : ∀ i x, x ∈ r.D → Ψ ((Q.S i).act x) = F.e i * Ψ x + C i)
    (hx : x ∈ closure r.D) {i j : ι} (hne : i ≠ j)
    (hz : (Q.S i).act x = (Q.S j).act x) : F.e i ≠ F.e j := by
  intro he
  apply constants_ne F (r.stream_arc hΨ) hne he
  have hi := r.stream_closed hΨ i x hx
  rw [hz,he,r.stream_closed hΨ j x hx] at hi
  exact add_left_cancel hi.symm

/-- Every collision with opposite signs is confined to a stream level
determined by a pair of constants. -/
theorem collision_height (r : Room Q)
    (hΨ : ∀ i x, x ∈ r.D → Ψ ((Q.S i).act x) = F.e i * Ψ x + C i)
    (hx : x ∈ closure r.D) {i j : ι} (hne : F.e i ≠ F.e j)
    (hz : (Q.S i).act x = (Q.S j).act x) : Ψ ((Q.S i).act x) = (C i + C j)/2 := by
  have hi := r.stream_closed hΨ i x hx
  have hj := r.stream_closed hΨ j x hx
  rw [← hz] at hj
  have he : F.e j = -F.e i := by
    rcases F.orient i with h|h
    · rw [h]
      exact (F.orient j).resolve_left fun h' => hne (h.trans h'.symm)
    · rw [h,neg_neg]
      exact (F.orient j).resolve_right fun h' => hne (h.trans h'.symm)
  rw [he,neg_mul] at hj
  linarith only [hi,hj]

end SingleControl.Fold
