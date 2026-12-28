module
public import SingleControl.WavePacketApprox
public import SingleControl.WavePacketField
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Approximation on a half-cylinder extended across the wall -/
@[expose] public noncomputable section
namespace SingleControl.WavePacket

variable {H : Ham} {k : ℕ}

/-- A depth translation changes just the two real amplitudes of each wave. -/
theorem Spectrum.depth_shift (h : Spectrum k H) (M : ℝ) :
    Spectrum k (fun x D => H x (D + M)) := by
  induction h with
  | basic n p hp a b =>
    let c := Real.exp (-((2 * (p:ℤ) + n : ℤ) : ℝ) * M)
    convert Spectrum.basic n p hp (a*c) (b*c) using 1
    funext x D
    dsimp only [tensor,c]
    rw [mul_add, Real.exp_add]
    ring
  | add _ _ ih ik => exact ih.add ik

theorem field_depth_shift (H : Ham) (M x D : ℝ) :
    field (fun u d => H u (d + M)) (x,D) = field H (x,D + M) := by
  simp only [field,dd,dx,deriv_comp_add_const]

/-- The approximation holds down to any prescribed negative depth.
The threshold for the allowed bracket lengths remains unchanged. -/
theorem shifted_spectrum (k : ℕ) (h : Smooth H) (hp : Function.Periodic H (2 * Real.pi))
    {R : ℝ} (hr : 0 < R) (hz : ∀ x D, R ≤ D → H x D = 0)
    (M : ℝ) (hm : 0 < M) {ε : ℝ} (hε : 0 < ε) :
    ∃ G, Spectrum k G ∧ ∀ x : ℝ × ℝ, -M ≤ x.2 → ‖field H x - field G x‖ ≤ ε := by
  let F : Ham := fun x D => H x (D + -M)
  have hs : Smooth F := ContDiff.comp h
    (contDiff_fst.prodMk (contDiff_snd.add contDiff_const))
  have hf : Function.Periodic F (2 * Real.pi) :=
    fun x => funext fun D => congrFun (hp x) (D + -M)
  have ht (x D : ℝ) (hd : R + M ≤ D) : F x D = 0 := hz x _ (by linarith)
  obtain ⟨G,hG,hc⟩ := spectrum_approx k hs hf (add_pos hr hm) ht hε
  refine ⟨_,hG.depth_shift M,?_⟩
  rintro ⟨x,D⟩ (hd : -M ≤ D)
  have hb := hc.field_bound (z := (x,D+M)) (show 0 ≤ D + M by linarith)
  unfold F at hb
  rw [field_depth_shift, add_neg_cancel_right] at hb
  rw [field_depth_shift]
  exact hb

end SingleControl.WavePacket
