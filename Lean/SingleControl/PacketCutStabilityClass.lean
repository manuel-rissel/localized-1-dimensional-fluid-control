module
public import SingleControl.PacketCutStability
public import SingleControl.PacketCutTubes
import Mathlib.Tactic.Positivity

/-! # The surviving class under arbitrary errors at every restart -/
@[expose] public noncomputable section
namespace SingleControl.PacketCut

open WavePacket WavePacket.Word Set

variable {U : Set ℝ} {b x y p z : Pt} {δ ε θ : ℝ} {E : ℕ → Pt → Pt}
    {W : List (Leg U)}

/-- Only nonnegative depth at cut endpoints is required in this
survival test. The error law A acts after the outward translation. -/
def LegExit (b : Pt) (W : List (Leg U)) (X : Pt) (θ : ℝ)
    (E : ℕ → Pt → Pt) (A : Pt → Pt) (x y : Pt) : Prop :=
  ∃ p, Executed b univ E W 0 x p ∧ y = A (p + θ • X) ∧ 0 ≤ y.2

theorem Executed.univ {S : Set Pt} {n : ℕ} (h : Executed b S E W n x y) :
    Executed b Set.univ E W n x y := by
  induction W generalizing n x with
  | nil => exact ⟨h.1,mem_univ _⟩
  | cons l L ih =>
    rw [Executed] at h
    obtain ⟨p,hp,ht⟩ := h
    exact ⟨p,route_enlarge hp (subset_univ _),ih ht⟩

namespace Band
variable {J I : Type} {B : Band J I} {K : Set ℝ} {F G : List (Leg B.U)}
    {c l R d M a t : ℝ} {k : ℤ} {i : J} {s : I → ℝ}
    {A A' : Pt → Pt} {E' : ℕ → Pt → Pt} {H : List (ℝ → Pt)}

theorem TestOne.errors_iff (h : B.TestOne K c l R M θ ε δ F)
    (hi : t ∈ K) (hz : Box c (l*θ^7) (R*θ^5) z) (hx : dist x (z + turn k) ≤ δ)
    (he : Errors δ E) (ha : ∀ p, dist (A p) p ≤ ε) (i : J) :
    let Y := LegExit (B.w i t,t) F (B.X i t) θ E A x
    ((∃ y, Y y) ↔ i = B.j) ∧ ∀ y, Y y → |y.2-1| ≤ θ*(M+1) := by
  obtain ⟨p,hp,hsel,hlost⟩ := (h i t hi z hz k).execute hx he 0
  dsimp only
  have valid (y) (hy : LegExit (B.w i t,t) F (B.X i t) θ E A x y) :
      i = B.j ∧ |y.2-1| ≤ θ*(M+1) := by
    obtain ⟨q,hq,rfl,hq'⟩ := hy
    rw [hq.unique hp] at hq' ⊢
    have hj : i = B.j := by_contra fun hn => hq'.not_gt (hlost hn _ (ha _))
    exact ⟨hj,(hsel hj).2 _ (ha _)⟩
  refine ⟨⟨fun ⟨y,hy⟩ => (valid y hy).1,?_⟩,fun y hy => (valid y hy).2⟩
  intro hj
  exact ⟨_,p,hp.univ,rfl,(show (0:ℝ) ≤ 1/2 by positivity).trans
    ((hsel hj).end_pos (ha _)).le⟩

variable [Fintype I]

/-- Arbitrary endpoint maps for each elementary leg of each list and
both cuts, plus arbitrary position errors in the intervening probes. -/
theorem TestTwo.errors_iff (h : B.TestTwo K a s c l R d M θ ε δ F G)
    (ht : 0 < θ) (hd : 0 < d) (hi : t ∈ K) (hz : Box c (l*θ^7) (R*θ^5) z)
    (hx : dist x (z + turn k) ≤ δ) (he : Errors δ E) (he' : Errors δ E')
    (ha : ∀ p, dist (A p) p ≤ ε) (ha' : ∀ p, dist (A' p) p ≤ ε)
    (hH : ProbeErrors θ δ (Probe B.V s i t) H) :
    let Y := fun y => ∃ p, LegExit (B.w i t,t) F (a • B.X i t) θ E A x p ∧
      LegExit (B.w i t,t) G (B.X i t) θ E' A' (p + probeEnd H) y
    ((∃ y, Y y) ↔ B.C i) ∧ ∀ y, Y y → |y.2-1| ≤ θ*(M+d) := by
  obtain ⟨p,hp,hlost,hsel⟩ := (h i t hi z hz k).execute hx he 0
  have hpδ : 0 ≤ δ := dist_nonneg.trans hx
  let v := A (p + θ • (a • B.X i t))
  have lift (hw : B.W i) :
      ∃ q, Executed (B.w i t,t) univ E' G 0 (v + probeEnd H) q ∧ B.Final θ d M ε i t q := by
    have hh := ((hsel hw).2 _ (ha _) H hH).2
    obtain ⟨q,hq,hq'⟩ := hh.execute (by rw [dist_self]; exact hpδ) he' 0
    exact ⟨q,hq.univ,hq'⟩
  dsimp only
  have valid (y) (hy : ∃ p, LegExit (B.w i t,t) F (a • B.X i t) θ E A x p ∧
      LegExit (B.w i t,t) G (B.X i t) θ E' A' (p + probeEnd H) y) :
      B.C i ∧ |y.2-1| ≤ θ*(M+d) := by
    obtain ⟨_,⟨q,hq,rfl,hq'⟩,r,hr,rfl,hr'⟩ := hy
    rw [hq.unique hp] at hq' hr
    have hw : B.W i := by_contra fun hn => hq'.not_gt (hlost hn _ (ha _))
    obtain ⟨q,hq,hq'⟩ := lift hw
    rw [hr.unique hq] at hr' ⊢
    have hc : B.C i := by_contra fun hn => hr'.not_gt (hq'.2 hn _ (ha' _))
    exact ⟨hc,(hq'.1 hc).2 _ (ha' _)⟩
  refine ⟨⟨fun ⟨y,hy⟩ => (valid y hy).1,?_⟩,fun y hy => (valid y hy).2⟩
  intro hc
  obtain ⟨q,hq,hq'⟩ := lift hc.1
  exact ⟨_,v,⟨p,hp.univ,rfl,(show 0 ≤ θ*d/2 by positivity).trans
    ((hsel hc.1).end_pos (ha _)).le⟩,q,hq,rfl,(show (0:ℝ) ≤ 1/2 by positivity).trans
    ((hq'.1 hc).end_pos (ha' _)).le⟩

end Band
end SingleControl.PacketCut
