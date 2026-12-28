module
public import SingleControl.PacketCutStability
public import SingleControl.PacketCutTubes

/-! # Symmetric position errors and reverse tests on actual survivors -/
@[expose] public noncomputable section
namespace SingleControl.PacketCut
open Set WavePacket WavePacket.Word

variable {U : Set ℝ} {b z x y : Pt} {W V : List (Leg U)} {S : Set Pt}
    {P : Pt → Prop} {δ ε κ : ℝ} {E : ℕ → Pt → Pt} {n : ℕ}

/-- Each leg may have a separate position perturbation at either end.
There is no a priori restriction on where a trajectory goes. -/
inductive Jumps (b : Pt) (δ : ℝ) : List (Leg U) → Pt → Pt → Prop where
  | nil (x : Pt) : Jumps b δ [] x x
  | leg (l : Leg U) {x u v y : Pt} (hx : dist x u ≤ δ)
      (h : Route b univ [l] u v) (hy : dist y v ≤ δ) : Jumps b δ [l] x y
  | append {W V : List (Leg U)} {x y z : Pt}
      (h : Jumps b δ W x y) (k : Jumps b δ V y z) : Jumps b δ (W++V) x z

theorem Jumps.reverse (h : Jumps b δ W x y) : Jumps b δ (inverse W) y x := by
  induction h with
  | nil => exact .nil _
  | leg l hx h hy => exact .leg (negateLeg l) hy (reverse_route h) hx
  | append _ _ ih ik =>
    rw [inverse_append]
    exact ik.append ih

theorem Executed.jumps (h : Executed b S E W n x y) (he : Errors δ E) :
    Jumps b δ W x y := by
  induction W generalizing n x with
  | nil => rw [h.1]; exact .nil _
  | cons l W ih =>
    obtain ⟨q,hq,hr⟩ := h
    have hd : 0 ≤ δ := dist_nonneg.trans (he n q)
    exact (Jumps.leg l (by simpa using hd : dist x x ≤ δ)
      (route_enlarge hq (subset_univ _)) (he n q)).append (ih hr)

theorem Restarts.start (h : Restarts b δ S P W x) (hd : 0 ≤ δ) : x ∈ S := by
  cases W with
  | nil => exact h.1
  | cons _ _ =>
    rw [Restarts] at h
    obtain ⟨u,rfl,hu,_⟩ := h
    exact (hu _ (left_mem_Icc.mpr zero_le_one)).2 _ (by simpa using hd)

theorem Restarts.split (h : Restarts b δ S P (W ++ V) x) (hd : 0 ≤ δ) :
    Restarts b δ S (fun q => Restarts b δ S P V q) W x := by
  induction W generalizing x with
  | nil =>
    rw [List.nil_append] at h
    exact ⟨h.start hd,h⟩
  | cons l W ih =>
    rw [List.cons_append,Restarts] at h
    obtain ⟨u,h₀,hu,h'⟩ := h
    exact ⟨u,h₀,hu,fun _ hq => ih (h' _ hq)⟩

theorem Jumps.test (h : Jumps b δ W x y) (hd : 0 ≤ δ)
    (hr : ∀ q, dist q x ≤ δ → Restarts b (2*δ) S P W q) :
    ∀ p, dist p y ≤ δ → P p := by
  induction h generalizing P with
  | nil => exact fun _ hq => (hr _ hq).2
  | @leg l x u v y hx h hy =>
    have hh := hr u (by rwa [dist_comm])
    rw [Restarts] at hh
    obtain ⟨f,h₀,hf,he⟩ := hh
    have hf' : Route b S [l] u (f 1) := by
      rw [← h₀]
      exact .leg l f (fun t ht => (hf t ht).1) fun t ht =>
        (hf t ht).2 _ (by rw [dist_self]; linarith)
    have eq := route_unique hf' h
    intro p hp
    exact (he p (by rw [eq]; exact (dist_triangle p y v).trans (by linarith))).2
  | append _ _ ih ik =>
    exact ik (ih fun q hq => (hr q hq).split (by positivity))

theorem LegTest.any_jumps (h : LegTest b W x κ (2*δ) P)
    (hd : 0 ≤ δ) (hr : Jumps b δ W x y) : P y ∧ κ < y.2 ∧ dist y x ≤ 23 := by
  have ht : ∀ q, dist q x ≤ δ →
      Restarts b (2*δ) {q | κ < q.2 ∧ dist q x ≤ 23} P W q :=
    fun q hq => h q (by linarith)
  have hq := hr.test hd ht y (by simpa using hd)
  have hs := hr.test (P := fun q => Restarts b (2*δ) {q | κ < q.2 ∧ dist q x ≤ 23} P [] q)
    hd (fun q hq => Restarts.split (V := []) (by simpa using ht q hq) (by positivity))
    y (by simpa using hd)
  exact ⟨hq,hs.1⟩

end SingleControl.PacketCut
