module
public import SingleControl.SquarePair

/-! # The action of a reflected pair on the labels of a lattice -/
@[expose] public noncomputable section
namespace SingleControl.Lattice
open MeasureTheory Set Filter Hamilton
open LocalizedBoundary LocalizedBoundary.Spatial

variable {h : ℝ} {I : Type} [DecidableEq I] {Ω : Set Plane}

theorem neighbour {c : Plane → Option I} {z : I → Index}
    (hc : ∀ x p, c x = some p ↔ x ∈ cell h (z p))
    (hi : ∀ i, cell h (z i) ⊆ Ω) (hp : 0 < h) {i j : I}
    (ha : Adj (z i) (z j)) : Neighbours Ω c i j := by
  classical
  obtain ⟨B,p⟩ := pair_of_adj hp ha
  refine ⟨B,p.cover.trans (union_subset (hi i) (hi j)),ae_restrict_of_ae ?_⟩
  filter_upwards [inner_ae h (z i),inner_ae h (z j)] with x hx hy
  by_cases he : x ∈ B.rect
  · simp only [he,↓reduceIte]
    rcases p.cover he with h₁|h₂
    · rw [(hc x i).mpr h₁,Option.map_some,Equiv.swap_apply_left]
      exact (hc _ _).mpr (p.reflect (hx h₁))
    · rw [(hc x j).mpr h₂,Option.map_some,Equiv.swap_apply_right]
      exact (hc _ _).mpr (p.rev.reflect (hy h₂))
  · simp only [he,↓reduceIte]
    cases hl : c x with
    | none => rfl
    | some k =>
      have hki : k ≠ i := by
        rintro rfl
        exact he (p.left (hx ((hc x _).mp hl)))
      have hkj : k ≠ j := by
        rintro rfl
        exact he (p.right (hy ((hc x _).mp hl)))
      rw [Option.map_some,Equiv.swap_apply_of_ne_of_ne hki hkj]

theorem unique_index {x : Plane} {i j : Index} (hp : 0 < h) (hi : x ∈ cell h i)
    (hj : x ∈ cell h j) : i = j := by
  have aux {a b : ℤ} {y : ℝ}
      (ha : y ∈ Ico (h*a) (h*(a+1:ℝ))) (hb : y ∈ Ico (h*b) (h*(b+1:ℝ))) : a = b := by
    have hu : a < b+1 := by
      exact_mod_cast (lt_of_mul_lt_mul_left (ha.1.trans_lt hb.2) hp.le)
    have hl : b < a+1 := by
      exact_mod_cast (lt_of_mul_lt_mul_left (hb.1.trans_lt ha.2) hp.le)
    omega
  exact Prod.ext (aux hi.1 hj.1) (aux hi.2 hj.2)

omit [DecidableEq I] in
theorem labels {z : I → Index} (hp : 0 < h) (hz : Function.Injective z) :
    ∃ c : Plane → Option I, ∀ x p, c x = some p ↔ x ∈ cell h (z p) := by
  classical
  have hex (x : Plane) : ∃ l : Option I, ∀ p, l = some p ↔ x ∈ cell h (z p) := by
    by_cases he : ∃ i, x ∈ cell h (z i)
    · obtain ⟨i,hi⟩ := he
      refine ⟨some i,fun p => ⟨fun h => (Option.some.inj h) ▸ hi,fun h =>
        congrArg some (hz (unique_index hp hi h))⟩⟩
    · exact ⟨none,fun p => by simp [show x ∉ cell h (z p) from fun h => he ⟨p,h⟩]⟩
  exact ⟨fun x => (hex x).choose,fun x => (hex x).choose_spec⟩

end SingleControl.Lattice
