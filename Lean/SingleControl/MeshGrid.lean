module
public import SingleControl.MeshSegment

/-! # Ordered times and uniqueness of the effective readings -/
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

theorem grid_times (ha : a < T) (hm : StrictMono τ)
    (ht : ∀ i, τ i ∈ Ioo a T ∧ τ i ∉ I) :
    Grid I T a (List.ofFn τ) := by
  induction n generalizing a with
  | zero => simpa [Grid] using ha
  | succ n ih =>
    rw [List.ofFn_succ,Grid]
    refine ⟨(ht 0).1.1,(ht 0).2,ih (ht 0).1.2 ?_ ?_⟩
    · intro i j hij
      exact hm (Fin.succ_lt_succ_iff.mpr hij)
    intro i
    exact ⟨⟨hm (Fin.succ_pos i),(ht i.succ).1.2⟩,(ht i.succ).2⟩

theorem ReadList.unique (h : ReadList dom Y f α g Q a x ts z)
    (h' : ReadList dom Y f α g Q a x ts q) (hY : ProfileLift p Y)
    (hc : Continuous α) (ht : Grid I T a ts) : z = q := by
  induction ts generalizing a x with
  | nil => exact ReadsPart.unique h h' hY hc ht.lt.le
  | cons b ts ih =>
    rw [Grid] at ht
    rw [ReadList] at h h'
    obtain ⟨r,hr,hr'⟩ := h
    obtain ⟨s,hs,hs'⟩ := h'
    obtain rfl := hr.unique hs hY hc ht.1.le
    exact ih hr' hs' ht.2.2

theorem Slot.read_list [CompactSpace L] (h : Slot p φ I A G D)
    (dom : Domain Ω Γ) (hY : ProfileLift p Y)
    (ha : 0 ≤ a) (hi : a ∉ I) (ht : Grid I T a ts) (Q : Scalar Ω →L[ℝ] Scalar Ω) :
    ∃ R : C(Data Ω T × L,Scalar Ω), ∀ x y, ReadList dom Y x.2
      (A y) ((G+D) y) Q a x.1 ts (R (x,y)) := by
  induction ts generalizing a with
  | nil =>
    have he : T ∉ I := by
      have hh := h.bg.inner
      rw [sub_self] at hh
      exact fun h' => (lt_irrefl T) (hh h').2
    exact h.segment dom hY ha ht.lt le_rfl hi he
  | cons b ts ih =>
    rw [Grid] at ht
    obtain ⟨R,hR⟩ := h.segment dom hY ha ht.1 ht.2.2.lt.le hi ht.2.1
    obtain ⟨V,hV⟩ := ih (ha.trans ht.1.le) ht.2.1 ht.2.2
    let E : C(Data Ω T × L, Data Ω T × L) :=
      ⟨fun i => ((recover dom (Q (R i)),i.1.2),i.2),
        (((recover dom).continuous.comp (Q.continuous.comp R.continuous)).prodMk
          continuous_fst.snd).prodMk continuous_snd⟩
    exact ⟨V.comp E,fun x y => ⟨_,hR x y,hV (recover dom (Q (R (x,y))),x.2) y⟩⟩

end SingleControl.Mesh
