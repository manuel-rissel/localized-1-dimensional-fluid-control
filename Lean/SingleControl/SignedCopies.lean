module
public import SingleControl.SignedPath

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The physical trace of a tied class as a sum of translated tests -/
@[expose] public noncomputable section
namespace SingleControl.Signed
open Set Filter Metric MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Reversal SingleControl.JointWall SingleControl.Bracket
open SingleControl.Cone.Rough SingleControl.Reset Planar.ArcControl
open scoped Topology ContDiff
set_option maxHeartbeats 600000

variable {Ω Γ E C D K : Set Plane} {c : Arcs Ω Γ} {p : Densities c}
  {dom : Domain Ω Γ} {Y : H Ω} {ψ χ : Plane → ℝ} {s : Switched.Stream}
  {r t ε δ a : ℝ}


variable {φ : ℝ → ℝ} {l u v : Cut.Passage Ω}


open SingleControl.Separate SingleControl.Inlet
variable {I : Set ℝ} {B : Band p t} {i j : Fibre p t} {L : Finset (Probe I)}
  {a₀ b₀ u y : ℝ}

/-- The class is fixed at a single height. Each offset is a difference
of actual physical arclengths at that height. -/
def tied (dom : Domain Ω Γ) (B : Band p t) (L : Finset (Probe I))
    (i : Fibre p t) (v : ℝ) : Finset (Fibre p t) := by
  classical
  let _ : Fintype (Fibre p t) :=
    (finite_level p (B.positive.trans B.centre.1) (B.regular t B.centre)).fintype
  exact Finset.univ.filter (fun j =>
    B.Tied i j (Separate.Y dom p) (Separate.V dom p) L v)

theorem mem_tied {v : ℝ} :
    j ∈ tied dom B L i v ↔ B.Tied i j (Separate.Y dom p) (Separate.V dom p) L v := by
  classical
  simp [tied]

def copies (dom : Domain Ω Γ) (B : Band p t) (L : Finset (Probe I)) (i : Fibre p t)
    (v : ℝ) (φ : ℝ → ℝ) (y : ℝ) :=
  ∑ j ∈ tied dom B L i v, φ (y + (B.a i v - B.a j v))

structure Stable (dom : Domain Ω Γ) (B : Band p t) (L : Finset (Probe I)) (i : Fibre p t)
    (v a b : ℝ) : Prop where
  inside : Ioo a b ⊆ Ioo B.low B.high
  center : v ∈ Ioo a b
  fixed : ∀ j, ∀ u ∈ Ioo a b,
    B.Tied i j (Separate.Y dom p) (Separate.V dom p) L v ↔
    B.Tied i j (Separate.Y dom p) (Separate.V dom p) L u

variable {v₀ : ℝ}

theorem Stable.offset (h : Stable dom B L i v₀ a₀ b₀)
    (hj : j ∈ tied dom B L i v₀) (hu : u ∈ Ioo a₀ b₀) :
    B.a i u = B.a j u + (B.a i v₀ - B.a j v₀) := by
  have he (s) (hs : s ∈ Ioo a₀ b₀) := (h.fixed j s hs).mp (mem_tied.mp hj)
  obtain ⟨d,hd⟩ := B.translation (Y := Separate.Y dom p) i j h.inside
    (fun _ hs => (he _ hs).1) (fun _ hs => (he _ hs).2.1)
  rw [hd v₀ h.center,add_sub_cancel_left,hd u hu]

theorem Stable.preimage (h : Stable dom B L i v₀ a₀ b₀)
    (hj : j ∈ tied dom B L i v₀) (hp : tsupport φ ⊆ B.a i '' Ioo a₀ b₀)
    (hne : φ (y + (B.a i v₀ - B.a j v₀)) ≠ 0) :
    ∃ u ∈ Ioo a₀ b₀, B.a j u = y ∧ p.u y = u := by
  obtain ⟨u,hu,he⟩ := hp (subset_tsupport _ hne)
  rw [h.offset hj hu] at he
  have he' := add_right_cancel he
  exact ⟨u,hu,he',he' ▸ B.right u (h.inside hu) j⟩

theorem Stable.off (h : Stable dom B L i v₀ a₀ b₀)
    (hp : tsupport φ ⊆ B.a i '' Ioo a₀ b₀) (hy : p.u y ∉ Ioo a₀ b₀) :
    copies dom B L i v₀ φ y = 0 := by
  apply Finset.sum_eq_zero
  intro j hj
  by_contra hn
  obtain ⟨u,hu,_,he⟩ := h.preimage hj hp hn
  exact hy (he.symm ▸ hu)

theorem Stable.trace (h : Stable dom B L i v₀ a₀ b₀) (hφ : ContDiff ℝ ∞ φ)
    (hp : tsupport φ ⊆ B.a i '' Ioo a₀ b₀) :
    Inlet.Trace c (copies dom B L i v₀ φ) := by
  refine ⟨ContDiff.sum fun _ _ => hφ.comp (contDiff_id.add contDiff_const),?_⟩
  intro y hy
  apply h.off hp
  exact fun hu => hy (positive_preimage p (B.positive.trans (h.inside hu).1) rfl)

theorem Stable.values (h : Stable dom B L i v₀ a₀ b₀)
    (hp : tsupport φ ⊆ B.a i '' Ioo a₀ b₀) (j : Fibre p t) (hu : u ∈ Ioo a₀ b₀) :
    (B.Tied i j (Separate.Y dom p) (Separate.V dom p) L u →
      copies dom B L i v₀ φ (B.a j u) = φ (B.a i u)) ∧
    (¬ B.Tied i j (Separate.Y dom p) (Separate.V dom p) L u →
      copies dom B L i v₀ φ (B.a j u) = 0) := by
  classical
  have hz (k) (hk : k ∈ tied dom B L i v₀) (hn : k ≠ j) :
      φ (B.a j u + (B.a i v₀ - B.a k v₀)) = 0 := by
    by_contra hne
    obtain ⟨w,_,he,he'⟩ := h.preimage hk hp hne
    rw [B.right u (h.inside hu)] at he'
    subst w
    exact hn (B.distinct u (h.inside hu) he)
  constructor
  · intro he
    have hj := mem_tied.mpr ((h.fixed j u hu).mpr he)
    unfold copies
    rw [Finset.sum_eq_single_of_mem j hj hz,h.offset hj hu]
  intro he
  refine Finset.sum_eq_zero fun k hk => hz k hk ?_
  rintro rfl
  exact he ((h.fixed _ u hu).mp (mem_tied.mp hk))

end SingleControl.Signed
