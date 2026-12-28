module
public import SingleControl.PacketCutClass

/-! # Entry to the inverse tests from arbitrary cut survivors -/
@[expose] public noncomputable section
namespace SingleControl.PacketCut
open WavePacket WavePacket.Word Set

variable {U : Set ℝ} {F : List (Leg U)} {b X z y : Pt} {θ κ ε : ℝ}

def StrongCut (X : Pt) (θ κ ε : ℝ) : Prop :=
  κ+2*ε ≤ -(θ • X).2 ∧ ε + θ*‖X‖ ≤ 2

/-- The true endpoint of the word (before its allowed error)
is already high enough to start the inverse. -/
theorem pre_cut (h : StrongCut X θ κ ε) (hy : 0 ≤ y.2)
    {p t : Pt} (ht : dist t p ≤ ε) (he : dist y (t + θ • X) ≤ ε) :
    κ ≤ p.2 := by
  have hh := (abs_le.mp (coords he).2).2
  rw [Prod.snd_add] at hh
  linarith [h.1,(abs_le.mp (coords ht).2).2]

/-- A reverse cut can also be started from an arbitrary nonnegative
depth and leaves a full extra ε buffer for the list. -/
theorem reverse_cut (h : StrongCut X θ κ ε) (ht : 0 < θ) (he : 0 < ε)
    (hk : 0 < κ) (hy : 0 ≤ y.2)
    {P : Pt → Prop} (hb : ∀ p : Pt, κ ≤ p.2 → P p) :
    Cut (-X) y θ (-(2*ε)) ε (fun p => κ+ε ≤ p.2 ∧ P p) := by
  constructor
  · intro s hs q hq
    have h' := (abs_le.mp (coords hq).2).1
    rw [smul_comm θ s,smul_neg,Prod.snd_add,Prod.smul_snd,Prod.snd_neg,smul_eq_mul] at h'
    have hh := mul_nonneg hs.1 (show 0 ≤ -(θ • X).2 by linarith [h.1])
    refine ⟨by linarith,(shift_dist ht hq).trans ?_⟩
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hs.1,norm_neg]
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (norm_nonneg _) hs.2) ht.le)).trans h.2
  intro p hp
  have hv := (abs_le.mp (coords hp).2).1
  rw [smul_neg,Prod.snd_add,Prod.snd_neg] at hv
  exact ⟨by linarith [h.1],hb p (by linarith [h.1])⟩

/-- An inverse execution bounds the incident-to-exit displacement
even for starts arbitrarily close to the wall. -/
theorem Exit.bound (h : Exit b F X θ ε z y) (ht : 0 < θ)
    (he' : ε < 1) (hc : StrongCut X θ κ ε) {P : Pt → Prop}
    (hb : ∀ p : Pt, κ ≤ p.2 → Robust b (inverse F) p (κ/8) ε P) :
    dist y z ≤ 26 ∧ ∃ p, κ ≤ p.2 ∧ Route b (Safe p (κ/8) ε 23) F z p ∧ P z := by
  obtain ⟨p,t,hp,htp,he,hy⟩ := h
  have hk := pre_cut hc hy htp he
  obtain ⟨q,hq,hq'⟩ := hb p hk
  have eq := route_unique hq (reverse_route hp)
  subst q
  have hε := dist_nonneg.trans htp
  have hz := (route_end hq) z (by simpa using hε)
  have hzy := (shift_dist ht he).trans hc.2
  have hr := reverse_route hq
  rw [inverse_inverse] at hr
  exact ⟨(dist_triangle4 y t p z).trans (by linarith [hz.2,dist_comm p z]),
    p,hk,hr,hq' _ (by simpa using hε)⟩

end SingleControl.PacketCut
