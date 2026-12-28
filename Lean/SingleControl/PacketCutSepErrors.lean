module
public import SingleControl.PacketCutTest
public import Mathlib.Data.List.Forall2

/-! # Accumulation of independent position errors on the probes -/
@[expose] public noncomputable section
namespace SingleControl.PacketCut
open Set

/-- Actual translations of the individual probe legs, measured from their
respective starting positions. Each may have a different error at each time. -/
def ProbeErrors (θ δ : ℝ) (L : List (ℝ × ℝ)) (G : List (ℝ → ℝ × ℝ)) : Prop :=
  List.Forall₂ (fun u g => ∀ s ∈ Icc (0:ℝ) 1, dist (g s) (θ • s • u) ≤ δ) L G

def probeEnd (G : List (ℝ → ℝ × ℝ)) : ℝ × ℝ := (G.map fun g => g 1).sum

/-- Actual displacement at a time in a leg, including the accumulated errors
of all the preceding legs. The empty itinerary contributes only zero. -/
def ProbeVisit (G : List (ℝ → ℝ × ℝ)) (z : ℝ × ℝ) : Prop :=
  z = probeEnd G ∨ ∃ pre g post s, G = pre ++ g :: post ∧ s ∈ Icc (0:ℝ) 1 ∧
    z = probeEnd pre + g s

variable {θ δ : ℝ} {L : List (ℝ × ℝ)} {G : List (ℝ → ℝ × ℝ)}

theorem ProbeErrors.endpoint (h : ProbeErrors θ δ L G) :
    dist (probeEnd G) (θ • L.sum) ≤ G.length * δ := by
  unfold ProbeErrors at h
  induction h with
  | nil => simp [probeEnd]
  | @cons u g L G hg _ ih =>
    have h₁ := hg 1 (right_mem_Icc.mpr zero_le_one)
    rw [one_smul] at h₁
    change dist (g 1 + probeEnd G) (θ • (u + L.sum)) ≤ _
    rw [smul_add,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm _ δ]
    exact dist_add_add_le_of_le h₁ ih

/-- Every perturbed visit is close to the corresponding scaled partial sum.
The same statement applies to the reversed negative list. -/
theorem ProbeErrors.visit (h : ProbeErrors θ δ L G) (hδ : 0 ≤ δ)
    {z : ℝ × ℝ} (hz : ProbeVisit G z) :
    ∃ v, Partial L v ∧ dist z (θ • v) ≤ L.length * δ := by
  have he : L.length = G.length := List.Forall₂.length_eq h
  rw [he]
  rcases hz with rfl | ⟨pre,g,post,s,rfl,hs,rfl⟩
  · exact ⟨L.sum,Or.inl rfl,h.endpoint⟩
  have hp : ProbeErrors θ δ (L.take pre.length) pre :=
    List.forall₂_take_append L pre (g::post) h
  obtain ⟨u,rest,hu,_,hr⟩ := List.forall₂_cons_right_iff.mp
    (List.forall₂_drop_append L pre (g::post) h)
  refine ⟨(L.take pre.length).sum + s • u,Or.inr
    ⟨L.take pre.length,u,rest,s,by rw [← hr,List.take_append_drop],hs,rfl⟩,?_⟩
  rw [smul_add]
  refine (dist_add_add_le_of_le hp.endpoint (hu s hs)).trans ?_
  rw [List.length_append,List.length_cons,Nat.cast_add,Nat.cast_add,Nat.cast_one]
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) post.length) hδ]

def exactProbe (θ : ℝ) (L : List (ℝ × ℝ)) := L.map fun u (s : ℝ) => θ • s • u

theorem probe_exact (L : List (ℝ × ℝ)) (θ : ℝ) (hδ : 0 ≤ δ) :
    ProbeErrors θ δ L (exactProbe θ L) := by
  induction L with
  | nil => exact List.Forall₂.nil
  | cons u L ih => exact List.Forall₂.cons (fun _ _ => by simpa) ih

/-- Reverse the perturbed curves themselves, measuring each displacement
from the endpoint of the corresponding forward leg. -/
def reverseProbe (G : List (ℝ → ℝ × ℝ)) := G.reverse.map fun g s => g (1-s) - g 1

theorem ProbeErrors.reverse (h : ProbeErrors θ δ L G) :
    ProbeErrors θ (2*δ) (undo L) (reverseProbe G) := by
  unfold ProbeErrors undo reverseProbe
  rw [List.forall₂_map_left_iff,List.forall₂_map_right_iff,List.forall₂_reverse_iff]
  unfold ProbeErrors at h
  induction h with
  | nil => exact List.Forall₂.nil
  | @cons u g L G hg _ ih =>
    refine List.Forall₂.cons (fun s hs => ?_) ih
    have ha := hg (1-s) ⟨by linarith [hs.2],by linarith [hs.1]⟩
    have hb := hg 1 (right_mem_Icc.mpr zero_le_one)
    have he : θ • s • (-u) = θ • (1-s) • u - θ • (1:ℝ) • u := by
      rw [sub_smul,smul_sub,smul_neg,smul_neg]
      abel
    change dist (g (1-s) - g 1) (θ • s • (-u)) ≤ 2*δ
    rw [he,sub_eq_add_neg (g (1-s)),sub_eq_add_neg (θ • (1-s) • u),two_mul]
    exact dist_add_add_le_of_le ha (by rw [dist_neg_neg]; exact hb)

/-- A single tolerance for all lists of at most n entries, regardless of
the level, direction, branch, or probe vector. -/
theorem probe_uniform_tolerance (n : ℕ) (θ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ L : List (ℝ × ℝ), L.length ≤ n → ∀ G, ProbeErrors θ δ L G →
      dist (probeEnd G) (θ • L.sum) < ε ∧
      ∀ z, ProbeVisit G z → ∃ v, Partial L v ∧ dist z (θ • v) < ε := by
  let δ := ε / (n + 1 : ℝ)
  have hδ : 0 < δ := by unfold δ; positivity
  have hb : n * δ < ε := by
    have hh : δ * (n + 1 : ℝ) = ε := div_mul_cancel₀ _ (by positivity)
    nlinarith
  refine ⟨δ,hδ,fun L hl G h => ?_⟩
  have he := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hl) hδ.le).trans_lt hb
  refine ⟨h.endpoint.trans_lt ?_,?_⟩
  · rwa [← List.Forall₂.length_eq h]
  · intro z hz
    obtain ⟨v,hv,hv'⟩ := h.visit hδ.le hz
    exact ⟨v,hv,hv'.trans_lt he⟩

theorem probe_length {J P : Type} [Fintype P] (BV : P → J → ℝ → ℝ × ℝ)
    (b : P → ℝ) (j : J) (t : ℝ) :
    (Probe BV b j t).length = Fintype.card P ∧
    (undo (Probe BV b j t)).length = Fintype.card P := by
  simp [Probe,undo]

/-- Convert the scaled translation test into an estimate for independently
perturbed leg displacements. One tolerance works for every itinerary of the
given length and for the same curves traversed in reverse. -/
theorem across_probe_errors (n : ℕ) (θ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ L : List Pt, L.length ≤ n → ∀ G, ProbeErrors θ δ L G →
      (∀ z γ P, Across L z θ γ ε P →
        P (z + probeEnd G) ∧
        ∀ u, ProbeVisit G u → γ < (z+u).2 ∧ dist (z+u) z ≤ 2) ∧
      (∀ z γ P, Across (undo L) z θ γ ε P →
        P (z + probeEnd (reverseProbe G)) ∧
        ∀ u, ProbeVisit (reverseProbe G) u → γ < (z+u).2 ∧ dist (z+u) z ≤ 2) := by
  obtain ⟨δ,hδ,ht⟩ := probe_uniform_tolerance n θ hε
  have aux (L : List Pt) (hl : L.length ≤ n) (G) (h : ProbeErrors θ δ L G)
      (z γ P) (ha : Across L z θ γ ε P) :
      P (z + probeEnd G) ∧ ∀ u, ProbeVisit G u → γ < (z+u).2 ∧ dist (z+u) z ≤ 2 := by
    obtain ⟨h₁,h₂⟩ := ht L hl G h
    refine ⟨ha.2 _ (by rw [dist_add_left]; exact h₁.le),?_⟩
    intro u hu
    obtain ⟨v,hv,hv'⟩ := h₂ _ hu
    exact ha.1 _ hv _ (by rw [dist_add_left]; exact hv'.le)
  refine ⟨δ/2,half_pos hδ,fun L hl G hg =>
    ⟨aux L hl G ?_,aux (undo L) (by simpa [undo] using hl) (reverseProbe G) ?_⟩⟩
  · clear hl
    unfold ProbeErrors at hg ⊢
    induction hg with
    | nil => exact List.Forall₂.nil
    | cons hh _ ih =>
      exact List.Forall₂.cons (fun s hs => (hh s hs).trans (half_le_self hδ.le)) ih
  · simpa only [show 2*(δ/2) = δ by ring] using hg.reverse

end SingleControl.PacketCut
