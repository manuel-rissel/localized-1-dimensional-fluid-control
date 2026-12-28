module
public import SingleControl.PacketCutTest
public import SingleControl.PacketCutSepErrors
public import SingleControl.PacketCutTow
import Mathlib.Tactic.Linarith

/-! # Clearance during the first cut and all probe legs -/
@[expose] public noncomputable section
namespace SingleControl.PacketCut
open Set WavePacket WavePacket.Word
variable {θ d r ε γ : ℝ} {z X Z : Pt} {L : List Pt} {k : ℤ} {Q : Pt → Prop}

/-- From a bound on the full probe tube to independently perturbed
individual legs, with their accumulated endpoint errors. -/
theorem Across.execute (h : Across L z θ γ ε Q) {δ : ℝ} (hd : 0 ≤ δ)
    (he : L.length * δ ≤ ε) {G : List (ℝ → Pt)} (hg : ProbeErrors θ δ L G) :
    (∀ v, ProbeVisit G v → γ < (z+v).2 ∧ dist (z+v) z ≤ 2) ∧ Q (z + probeEnd G) := by
  constructor
  · intro v hv
    obtain ⟨p,hp,hq⟩ := hg.visit hd hv
    exact h.1 p hp _ (by rw [dist_add_left]; exact hq.trans he)
  · apply h.2
    rw [dist_add_left]
    rw [List.Forall₂.length_eq hg] at he
    exact hg.endpoint.trans he

theorem through (ht : 0 < θ) (hd : 0 < d) (hr : r < d/16)
    (hs : θ*d < 1/4) (he : ε < θ*r/64)
    (hx : ‖X‖ ≤ d/8) (hp : ∀ v, Partial L v → ‖v‖ < d/128)
    (hz : dist z ((0,θ*d) + turn k) ≤ θ*r/8)
    (hv : dist ((0,d) + (X + L.sum)) Z ≤ r/8)
    (hf : ∀ q, dist q (θ • Z + turn k) ≤ θ*r/2 → Q q) :
    Cut X z θ (θ*d/2) ε (fun y => Across L y θ (θ*d/2) ε Q) := by
  have hm := mul_lt_mul_of_pos_left hr ht
  have hn := mul_pos ht hd
  have hl := (abs_le.mp (coords hz).2).1
  simp only [Prod.snd_add,turn,add_zero] at hl
  refine ⟨partial_cut ht hx (by linarith) (by linarith),?_⟩
  intro y hy
  have hyv := (shift_dist ht hy).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hx ht.le))
  have hyd := (abs_le.mp (coords hyv).2).1
  refine ⟨fun v hv => shift_safe ht (hp v hv).le (by linarith) (by linarith),?_⟩
  intro q hq
  apply hf
  have htotal : dist q (z + θ • (X + L.sum)) ≤ ε+ε := by
    rw [smul_add,← add_assoc]
    exact (dist_triangle _ (y + θ • L.sum) _).trans (add_le_add hq (by rwa [dist_add_right]))
  have hpush : dist (z + θ • (X + L.sum))
      (θ • ((0,d) + (X + L.sum)) + turn k) ≤ θ*r/8 := by
    rw [smul_add θ ((0,d) : Pt),add_right_comm _ _ (turn k),dist_add_right]
    simpa using hz
  have hband : dist (θ • ((0,d) + (X + L.sum)) + turn k) (θ • Z + turn k) ≤ θ*(r/8) := by
    rw [dist_add_right,scale_dist ht]
    exact mul_le_mul_of_nonneg_left hv ht.le
  have hpos : 0 ≤ θ*r := mul_nonneg ht.le (by linarith [show 0 ≤ dist ((0,d) + (X + L.sum)) Z from dist_nonneg])
  exact (dist_triangle _ _ _).trans ((add_le_add htotal
    ((dist_triangle _ _ _).trans (add_le_add hpush hband))).trans (by linarith))

/-- Decide the last cut on one of the transported discs. -/
theorem last_test {m M : ℝ} {q T : Pt}
    (ht : 0 < θ) (hd : 0 < d) (hdm : 10*d < m) (hr : r < d/16)
    (hs : θ*d < 1/4) (hM : θ*M < 1/4) (he : ε < θ*d/64)
    (hx : ‖X‖ ≤ M) (ho : X.2 ≤ -m)
    (hq : q.2 = 1) (hb : Core d Z)
    (hz : dist z (aim T Z q θ + turn k) ≤ θ*r + ε) :
    (Z = T → Cut X z θ (1/2) ε (fun p => |p.2-1| ≤ θ*(M+d))) ∧
    (Z ≠ T → Lost X z θ ε) := by
  have hl := (coords hz).2
  simp only [Prod.snd_add,turn,add_zero,aim] at hl
  have hr' := mul_lt_mul_of_pos_left hr ht
  have hp := mul_pos ht hd
  constructor
  · intro heq
    rw [ite_eq_left heq,hq] at hl
    exact finish ht hs hM he hx (by linarith)
  · intro hne
    rw [ite_eq_right hne,Prod.smul_snd,smul_eq_mul] at hl
    have hh := mul_le_mul_of_nonneg_left hb.2.2 ht.le
    have hm := mul_lt_mul_of_pos_left hdm ht
    have h := outward ht zero_lt_one ho (z := z) (ε := ε)
      (by linarith [(abs_le.mp hl).2])
    simpa using h

end SingleControl.PacketCut
