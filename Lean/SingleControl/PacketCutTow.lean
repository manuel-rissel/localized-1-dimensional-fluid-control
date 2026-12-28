module
public import SingleControl.PacketCutDetour
public import SingleControl.PacketCutChain
public import SingleControl.PacketCutHam
import Mathlib.Tactic.Linarith

/-! # A common motion of one disc with all remaining discs stationary -/
@[expose] public noncomputable section
namespace SingleControl.PacketCut
open Set Metric Real WavePacket WavePacket.Word
variable {J : Type} [Finite J] {d θ r A a : ℝ} {x p v : Pt} {Z : J → Pt}

def aim (x z p : Pt) (θ : ℝ) : Pt := if z = x then p else θ • z

theorem one_sweep (hA : A < π) (ho : ∀ z ∈ obstacles Z x θ r, |z.1| < π)
    (hs : Sweep A d (obstacles Z x θ r) p v (θ*r)) :
    ∃ H : Ham, Localized H A d 2 ∧
      ∀ i m (u : ℝ → Pt), dist (u 0) (aim x (Z i) p θ + turn m) ≤ θ*r →
      (∀ s, HasDerivAt u (field H (u s)) s) →
      ∀ s ∈ Icc (0:ℝ) 1, dist (u s) (aim x (Z i) (p+s • v) θ + turn m) =
        dist (u 0) (aim x (Z i) p θ + turn m) := by
  obtain ⟨H,hl,hgo,hstay⟩ := translation (d := d) (R := 2) hA
    (isCompact_closedBall p (θ*r)) (closed_obstacles _ _ _ _) ho v hs
  refine ⟨H,hl,?_⟩
  intro i m u hu hd s h
  let z := u 0 - turn m
  have h₀ : u 0 = z + turn m := (sub_add_cancel _ _).symm
  have hz : z ∈ closedBall (aim x (Z i) p θ) (θ*r) := by
    rw [mem_closedBall,← dist_add_right _ _ (turn m),← h₀]
    exact hu
  by_cases hi : Z i = x
  · simp only [aim,ite_eq_left hi] at hz ⊢
    have hh := translate_path hl.smooth h₀ hd (hgo z hz m) s h
    rw [hh,h₀,add_right_comm p (s • v),dist_add_right]
  · simp only [aim,ite_eq_right hi] at hz ⊢
    have hfix := hstay z (mem_iUnion₂.mpr ⟨i,hi,hz⟩) m
    rw [← h₀] at hfix
    have hh : ∀ t, HasDerivAt u ((1:ℝ) • field H (u t)) t := by simpa using hd
    rw [stationary hl.smooth hh hfix s]

theorem tow (hd : 0 < d) (ha : a ∈ Ioo (0:ℝ) d)
    (hr : r ∈ Ioo (0:ℝ) (d/16)) (hx : Core d x) (hz : ∀ j, Core d (Z j))
    (hf : ∀ j, Z j ≠ x → ∀ s ∈ Icc (0:ℝ) 1, 4*r < dist (x+s • (a,d)) (Z j))
    (ht : 0 < θ) (hsmall : θ*d < 1/4) (hA : 2*(θ*d) < A) (hπ : A < π) :
    ∃ (H L : Ham) (q : Pt), Localized H A (θ*d/4) 2 ∧ Localized L A (θ*d/4) 2 ∧
      dist q (0,1) ≤ 2*(θ*d) ∧ q.2 = 1 ∧
      ∀ ε : ℝ, ε < θ*r/8 → ∀ i m (z y : Pt), dist z (θ • Z i + turn m) ≤ θ*r/2 →
        Result H L 1 ε z y → dist y (aim x (Z i) q θ + turn m) < θ*r := by
  obtain ⟨ho,v,u,hs,hs',hm,hq⟩ := detour hd ha hr hx hz hf ht hsmall hA hπ
  obtain ⟨H,hl,hh⟩ := one_sweep hπ ho hs
  obtain ⟨L,hl',hlift⟩ := one_sweep hπ ho hs'
  refine ⟨H,L,_,hl,hl',hm,hq,?_⟩
  rintro ε he i m z y hzi ⟨f,g,⟨h₀,hd₀⟩,hem,⟨_,hd₁⟩,hend⟩
  have hrp := mul_pos ht hr.1
  have hstart : dist (f 0) (aim x (Z i) (θ • x) θ + turn m) ≤ θ*r/2 := by
    have hh₀ : aim x (Z i) (θ • x) θ = θ • Z i := by
      unfold aim
      split
      · rename_i eq; rw [eq]
      · rfl
    rw [h₀,hh₀]
    exact hzi
  have h₁ := hh i m f (by linarith) hd₀ 1 (right_mem_Icc.mpr zero_le_one)
  rw [one_smul] at h₁
  have hmid : dist (g 0) (aim x (Z i) (θ • x + v) θ + turn m) < θ*r/2 + ε :=
    (dist_triangle _ (f 1) _).trans_lt (by linarith)
  have h₂ := hlift i m g (by linarith) hd₁ 1 (right_mem_Icc.mpr zero_le_one)
  rw [one_smul] at h₂
  exact (dist_triangle _ (g 1) _).trans_lt (by linarith)

end SingleControl.PacketCut
