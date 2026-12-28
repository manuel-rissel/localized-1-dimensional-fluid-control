module
public import SingleControl.SignedRealizationRoute

/-! # Signed affine copies and literal execution order -/

@[expose] public noncomputable section
namespace SingleControl.SignedRealization
open Set Filter Metric MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Reversal SingleControl.JointWall SingleControl.Bracket
open SingleControl.Cone.Rough SingleControl.Reset Planar.ArcControl
open SingleControl.Signed (Approximable Played Links through continuous_moves zero_field inlet_closed
  disjoint move_sub scalar Positive positive_source positive_weighted field_neg extend_clear)
open scoped Topology ContDiff

variable {Ω Γ E C D K : Set Plane} {c : Arcs Ω Γ} {p : Densities c}
  {dom : Domain Ω Γ} {Y : H Ω} {ψ χ : Plane → ℝ} {s : Switched.Stream}
  {r t ε δ a : ℝ} {φ : ℝ → ℝ} {l u v : Cut.Passage Ω}

variable {I : Law p}


open SingleControl.Inlet
variable {B : Band p t} {i j : Fibre p t} {L F : Finset (Probe I)}
  {a₀ b₀ y v₀ u₀ : ℝ}

/-- The class is fixed at a single height. Each offset is a difference
of actual physical arclengths at that height. -/
def tied (dom : Domain Ω Γ) (B : Band p t) {I : Law p} (L : Finset (Probe I))
    (i : Fibre p t) (v : ℝ) : Finset (Fibre p t) := by
  classical
  let _ : Fintype (Fibre p t) :=
    (finite_level p (B.positive.trans B.centre.1) (B.regular t B.centre)).fintype
  exact Finset.univ.filter (fun j =>
    B.SignedTied i j I.φ (Separate.Y dom p) (V dom p) L v)

theorem mem_tied {v : ℝ} :
    j ∈ tied dom B L i v ↔ B.SignedTied i j I.φ (Separate.Y dom p) (V dom p) L v := by
  classical
  simp [tied]


def copySign (B : Band p t) (i j : Fibre p t) (v : ℝ) :=
  Real.sign (deriv p.u (B.a j v) / deriv p.u (B.a i v))

def fromBranch (B : Band p t) (i j : Fibre p t) (v y : ℝ) :=
  B.a i v + copySign B i j v * (y - B.a j v)

def copies (dom : Domain Ω Γ) (B : Band p t) {I : Law p} (L : Finset (Probe I)) (i : Fibre p t)
    (v : ℝ) (φ : ℝ → ℝ) (y : ℝ) :=
  ∑ j ∈ tied dom B L i v, copySign B i j v * φ (fromBranch B i j v y)

structure Stable (dom : Domain Ω Γ) (B : Band p t) {I : Law p} (L : Finset (Probe I)) (i : Fibre p t)
    (v a b : ℝ) : Prop where
  inside : Ioo a b ⊆ Ioo B.low B.high
  center : v ∈ Ioo a b
  fixed : ∀ j, ∀ u ∈ Ioo a b,
    B.SignedTied i j I.φ (Separate.Y dom p) (V dom p) L v ↔
    B.SignedTied i j I.φ (Separate.Y dom p) (V dom p) L u


theorem Stable.rigid (h : Stable dom B L i v₀ a₀ b₀)
    (hj : j ∈ tied dom B L i v₀) :
    ∃ d, B.SignedCopies i j I.φ (Separate.Y dom p)
      (fun k : ↥L => V dom p k.val) a₀ b₀ (copySign B i j v₀) d := by
  have he (s) (hs : s ∈ Ioo a₀ b₀) := (h.fixed j s hs).mp (mem_tied.mp hj)
  obtain ⟨e,d,hd⟩ := B.signed_copies i j (Y := Separate.Y dom p) (φ := I.φ)
    (V := fun k : ↥L => V dom p k.val) h.inside (fun _ hs => (he _ hs).1)
    (fun _ hs => (he _ hs).2.1) (fun k _ hs => (he _ hs).2.2 k.val k.property)
  exact ⟨d,(show copySign B i j v₀ = e from hd.sign v₀ h.center).symm ▸ hd⟩

theorem Stable.offset (h : Stable dom B L i v₀ a₀ b₀)
    (hj : j ∈ tied dom B L i v₀) (hu : u₀ ∈ Ioo a₀ b₀) :
    B.a i u₀ = fromBranch B i j v₀ (B.a j u₀) := by
  obtain ⟨d,hd⟩ := h.rigid hj
  unfold fromBranch
  rw [hd.offset u₀ hu,hd.offset v₀ h.center]
  rcases hd.orientation with h|h <;> rw [h] <;> ring

theorem Stable.preimage (h : Stable dom B L i v₀ a₀ b₀)
    (hj : j ∈ tied dom B L i v₀) (hp : tsupport φ ⊆ B.a i '' Ioo a₀ b₀)
    (hne : φ (fromBranch B i j v₀ y) ≠ 0) :
    ∃ u ∈ Ioo a₀ b₀, B.a j u = y ∧ p.u y = u := by
  obtain ⟨u,hu,he⟩ := hp (subset_tsupport _ hne)
  obtain ⟨d,hd⟩ := h.rigid hj
  rw [h.offset hj hu] at he
  unfold fromBranch at he
  have hn : copySign B i j v₀ ≠ 0 := by rcases hd.orientation with h|h <;> simp [h]
  have hy := sub_left_inj.mp (mul_left_cancel₀ hn (add_left_cancel he))
  exact ⟨u,hu,hy,hy ▸ B.right u (h.inside hu) j⟩

theorem Stable.off (h : Stable dom B L i v₀ a₀ b₀)
    (hp : tsupport φ ⊆ B.a i '' Ioo a₀ b₀) (hy : p.u y ∉ Ioo a₀ b₀) :
    copies dom B L i v₀ φ y = 0 := by
  apply Finset.sum_eq_zero
  intro j hj
  by_contra hn
  obtain ⟨u₀,hu,_,he⟩ := h.preimage hj hp (right_ne_zero_of_mul hn)
  exact hy (he.symm ▸ hu)

theorem Stable.trace (h : Stable dom B L i v₀ a₀ b₀) (hφ : ContDiff ℝ ∞ φ)
    (hp : tsupport φ ⊆ B.a i '' Ioo a₀ b₀) :
    Inlet.Trace c (copies dom B L i v₀ φ) := by
  refine ⟨ContDiff.sum fun _ _ => contDiff_const.mul (hφ.comp (contDiff_const.add
    (contDiff_const.mul (contDiff_id.sub contDiff_const)))),?_⟩
  intro y hy
  apply h.off hp
  exact fun hu => hy (positive_preimage p (B.positive.trans (h.inside hu).1) rfl)

theorem Stable.values (h : Stable dom B L i v₀ a₀ b₀)
    (hp : tsupport φ ⊆ B.a i '' Ioo a₀ b₀) (j : Fibre p t) (hu : u₀ ∈ Ioo a₀ b₀) :
    (B.SignedTied i j I.φ (Separate.Y dom p) (V dom p) L u₀ →
      copies dom B L i v₀ φ (B.a j u₀) = copySign B i j u₀ * φ (B.a i u₀)) ∧
    (¬ B.SignedTied i j I.φ (Separate.Y dom p) (V dom p) L u₀ →
      copies dom B L i v₀ φ (B.a j u₀) = 0) := by
  classical
  have hz (k) (hk : k ∈ tied dom B L i v₀) (hn : k ≠ j) :
      copySign B i k v₀ * φ (fromBranch B i k v₀ (B.a j u₀)) = 0 := by
    by_contra hne
    obtain ⟨w,_,he,he'⟩ := h.preimage hk hp (right_ne_zero_of_mul hne)
    rw [B.right u₀ (h.inside hu)] at he'
    subst w
    exact hn (B.distinct u₀ (h.inside hu) he)
  constructor
  · intro he
    have hj := mem_tied.mpr ((h.fixed j u₀ hu).mpr he)
    unfold copies
    obtain ⟨d,hd⟩ := h.rigid hj
    rw [Finset.sum_eq_single_of_mem j hj hz,h.offset hj hu,
      show copySign B i j u₀ = copySign B i j v₀ from hd.sign u₀ hu]
  intro he
  refine Finset.sum_eq_zero fun k hk => hz k hk ?_
  rintro rfl
  exact he ((h.fixed _ u₀ hu).mp (mem_tied.mp hk))


theorem stable_window {U : Set ℝ} (a : Persistent dom B F U) (q : Window B U v₀)
    (i : Fibre p t) : Stable dom B F i v₀ q.left q.right :=
  ⟨q.sub.trans a.inside,q.mem,fun j u hu => a.tied i j v₀ (q.sub q.mem) u (q.sub hu)⟩

end SingleControl.SignedRealization
