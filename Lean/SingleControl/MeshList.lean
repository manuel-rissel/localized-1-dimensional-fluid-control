module
public import SingleControl.MeshRestart
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # One continuous physical program for a finite list of jumps -/
@[expose] public noncomputable section
namespace SingleControl.Mesh
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open Planar.ArcControl SingleControl.Reset SingleControl.JointWall
open SingleControl.Cone.Rough SingleControl.Wall
open scoped Topology ContDiff
set_option maxHeartbeats 600000
variable {Ω Γ : Set Plane} {dom : Domain Ω Γ} {c : Arcs Ω Γ} {p : Densities c}
  {Y : H Ω} {φ α β : ℝ → ℝ} {T a b d s e w η ε : ℝ}
  {K L : Type} [TopologicalSpace K] [TopologicalSpace L]
  {X : C(K,Solenoidal Ω)} {F : C(K,Drive Ω T)} {x : Solenoidal Ω} {q z : Scalar Ω}
  {A B : L → ℝ → ℝ} {G D : C(L,Signals c T)} {I J : Set ℝ}
  {f : Drive Ω T} {g : Signals c T} {Q : Scalar Ω →L[ℝ] Scalar Ω}
  {n : ℕ} {τ : Fin n → ℝ} {ts : List ℝ}

variable [CompactSpace L] [T2Space L]

theorem Slot.physical_list (h : Slot p φ I A G D) (dom : Domain Ω Γ) (hY : ProfileLift p Y)
    (hφ : Inlet.Trace c φ) (hne : ∃ y, φ y ≠ 0) (hk : Kick dom c Y φ Q w e)
    (ha : 0 ≤ a) (hi : a ∉ I) (ht : Grid I T a ts) (hη : 0 < η) (hε : 0 < ε) :
    ∀ {P : Type} [TopologicalSpace P] [CompactSpace P] [T2Space P]
      (X : C(P,Solenoidal Ω)) (F : C(P,Drive Ω T)),
    ∃ B, Budget a T A B (ts.length*w) (ts.length*e+η) ∧
      ∃ Z : C(P × L,Scalar Ω), ∀ k y,
        Acts dom c Y φ a T (F k) (B y) (X k) (Z (k,y)) ∧
        ∀ q, ReadList dom Y (F k) (A y) ((G+D) y) Q a (X k) ts q →
          ‖Z (k,y)-q‖ < ε := by
  induction ts generalizing a η ε with
  | nil =>
    have hj : T ∉ I := by
      have hu := h.bg.inner
      rw [sub_self] at hu
      exact fun ht' => (lt_irrefl T) (hu ht').2
    intro P _ _ _ X F
    simp only [List.length_nil,Nat.cast_zero,zero_mul,zero_add,ReadList]
    exact h.physical dom hY hφ hne ha ht.lt le_rfl hi hj hη hε X F
  | cons b ts ih =>
    intro P _ _ _ X F
    rw [Grid] at ht
    obtain ⟨hab,hj,ht⟩ := ht
    have hb := ha.trans hab.le
    obtain ⟨R,hR⟩ := h.segment dom hY ha hab ht.lt.le hi hj
    obtain ⟨V,hV⟩ := h.read_list dom hY hb hj ht Q
    let W : C(P × L,Scalar Ω) := ⟨fun i => Q (R ((X i.1,F i.1),i.2)),
      Q.continuous.comp (R.continuous.comp
        (((X.continuous.comp continuous_fst).prodMk
          (F.continuous.comp continuous_fst)).prodMk continuous_snd))⟩
    obtain ⟨δ,hδ,hr⟩ := restart dom V W F (half_pos hε)
    obtain ⟨B,hB,Z,hZ⟩ := h.impulse dom hY hφ hne ha hab ht.lt.le hi hj
      (half_pos hη) hδ X F hk
    let X' : C(P × L,Solenoidal Ω) :=
      ⟨fun i => recover dom (Z i),(recover dom).continuous.comp Z.continuous⟩
    let F' := F.comp (ContinuousMap.fst : C(P × L,P))
    obtain ⟨B',hB',Z',hZ'⟩ := ih hb hj ht (half_pos hη) (half_pos hε) X' F'
    have hu : Supported a b B := hB.program
    have hv : Supported b T B' := hB'.program
    refine ⟨B+B',?_,⟨fun i => Z' (i,i.2),Z'.continuous.comp
      (continuous_id.prodMk continuous_snd)⟩,?_⟩
    · rw [List.length_cons,Nat.cast_add,Nat.cast_one,
        show (ts.length+1:ℝ)*w = w+ts.length*w by ring,
        show (ts.length+1:ℝ)*e+η = e+η/2+(ts.length*e+η/2) by ring]
      exact hB.join hB' ha hab.le ht.lt.le
    intro k y
    refine ⟨hu.chain hv hab.le ht.lt.le (hZ k y).1 (hZ' (k,y) y).1,?_⟩
    rintro q ⟨r,hr₁,hr₂⟩
    have hg := hR (X k,F k) y
    have h₁ := hr k y (Z (k,y)) ((hZ k y).2 _ hg)
    have h₂ := (hZ' (k,y) y).2 _ (hV (X' (k,y),F k) y)
    have hc := (h.bg.valid y).smooth.continuous
    have he := hr₁.unique hg hY hc hab.le
    subst r
    have hq := hr₂.unique (hV (recover dom (W (k,y)),F k) y) hY hc ht
    rw [hq]
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans_lt
      ((add_lt_add h₂ h₁).trans_eq (add_halves _))

end SingleControl.Mesh
