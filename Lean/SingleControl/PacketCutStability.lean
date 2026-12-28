module
public import SingleControl.PacketCutStabilityBand
public import SingleControl.PacketCutLive

/-! # Executing individual position errors

A different error map may be prescribed at every elementary endpoint.
Its value can depend on the position reached there. No continuity
assumption on any of these maps is used.
-/
@[expose] public noncomputable section
namespace SingleControl.PacketCut

open WavePacket WavePacket.Word Set Filter
open scoped Topology

variable {U : Set ℝ} {b x y z : Pt} {δ : ℝ} {S C : Set Pt}
    {P : Pt → Prop} {E : ℕ → Pt → Pt} {W : List (Leg U)} {n : ℕ}

/-- Execution of the actual elementary list, with a prescribed restart
after each leg. The second point is the output after the last error. -/
def Executed (b : Pt) (S : Set Pt) (E : ℕ → Pt → Pt) :
    List (Leg U) → ℕ → Pt → Pt → Prop
  | [], _, x, y => x = y ∧ x ∈ S
  | l :: L, n, x, y => ∃ p, Route b S [l] x p ∧ Executed b S E L (n+1) (E n p) y

theorem Executed.unique (h : Executed b S E W n x y)
    (k : Executed b C E W n x z) : y = z := by
  induction W generalizing n x with
  | nil => exact h.1.symm.trans k.1
  | cons l L ih =>
    rw [Executed] at h k
    obtain ⟨p,hp,h⟩ := h
    obtain ⟨q,hq,k⟩ := k
    rw [route_unique hp hq] at h
    exact ih h k

theorem Restarts.execute (h : Restarts b δ S P W x) (he : Errors δ E) (n : ℕ) :
    ∃ y, Executed b S E W n x y ∧ P y := by
  induction W generalizing x n with
  | nil => exact ⟨x,⟨rfl,h.1⟩,h.2⟩
  | cons l L ih =>
    rw [Restarts] at h
    obtain ⟨v,rfl,hv,hr⟩ := h
    obtain ⟨y,hy,hP⟩ := ih (hr _ (he n _)) (n+1)
    have hd : 0 ≤ δ := dist_nonneg.trans (he n (v 1))
    have hv' := Route.leg (b := b) (C := S) l v (fun t ht => (hv t ht).1)
      (fun t ht => (hv t ht).2 _ (by rw [dist_self]; exact hd))
    exact ⟨y,⟨v 1,hv',hy⟩,hP⟩

theorem Restarts.any_run (h : Restarts b δ S P W x) (he : Errors δ E)
    (hr : Executed b C E W n x y) : Executed b S E W n x y ∧ P y := by
  obtain ⟨q,hq,hP⟩ := h.execute he n
  rw [hr.unique hq]
  exact ⟨hq,hP⟩

theorem LegTest.execute {κ : ℝ} (h : LegTest b W z κ δ P) (hx : dist x z ≤ δ)
    (he : Errors δ E) (n : ℕ) :
    ∃ y, Executed b {q | κ < q.2 ∧ dist q z ≤ 23} E W n x y ∧ P y :=
  (h x hx).execute he n

namespace Band

variable {J Q : Type} [Fintype J] [Fintype Q] {B : Band J Q}
    {F G : List (Leg B.U)} {K : Set ℝ} {a c l R d M θ ε : ℝ} {β : Q → ℝ}

/-- The two-cut test with arbitrary independently chosen error maps for
the two lists and imperfect probe displacements. Every cut starts at
the perturbed output and every elementary leg starts at the preceding
perturbed endpoint. Nonselected cases carry the negative-depth test. -/
theorem Two.execute (h : B.Two K a β c l R d M θ ε F G)
    (lev : Levels B.U K B.w B.j) (hl : 0 < l) (ht : 0 < θ) (hd : 0 < d) (he : 0 < ε) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ i, ∀ t ∈ K, ∀ z, Box c (l*θ^7) (R*θ^5) z → ∀ k : ℤ,
      ∀ x, dist x (z + turn k) ≤ δ → ∀ E₁ E₂, Errors δ E₁ → Errors δ E₂ →
        ∃ p, Executed (B.w i t,t) {q | l*θ^7/4/8 < q.2 ∧ dist q (z + turn k) ≤ 23} E₁ F 0 x p ∧
          (¬ B.W i → Lost (a • B.X i t) p θ ε) ∧
          (B.W i → Cut (a • B.X i t) p θ (θ*d/2) ε (fun y =>
            ProbeTest (Probe B.V β i t) y θ (θ*d/2) δ (fun q =>
              ∃ r, Executed (B.w i t,t) {s | θ*d/4/8 < s.2 ∧ dist s q ≤ 23} E₂ G 0 q r ∧
                B.Final θ d M ε i t r))) := by
  filter_upwards [h.individual lev hl ht hd he,show ∀ᶠ u : ℝ in 𝓝[>] 0, 0 < u from
    self_mem_nhdsWithin] with δ hh hp
  intro i t hk z hz k x hx E₁ E₂ he₁ he₂
  obtain ⟨p,hp',hlose,hcut⟩ := (hh i t hk z hz k).execute hx he₁ 0
  refine ⟨p,hp',hlose,fun hi => ⟨(hcut hi).1,?_⟩⟩
  intro y hy H hH
  obtain ⟨hv,hr⟩ := (hcut hi).2 y hy H hH
  exact ⟨hv,hr.execute (by rw [dist_self]; exact hp.le) he₂ 0⟩

end Band
end SingleControl.PacketCut
