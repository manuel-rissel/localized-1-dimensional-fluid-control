module
public import SingleControl.WavePacketDepth
public import SingleControl.WavePacketFourier
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Joint approximation by frequencies with a common bracket-length threshold -/
@[expose] public noncomputable section
namespace SingleControl.WavePacket
open scoped ContDiff

/-- Each term is realizable at every length between two and k+1. -/
inductive Spectrum (k : ℕ) : Ham → Prop
  | basic (n : ℤ) (p : ℕ) (hp : n.natAbs + k + 1 ≤ p) (a b : ℝ) :
      Spectrum k (tensor (fun x => a * Real.cos ((n:ℝ)*x) + b * Real.sin ((n:ℝ)*x))
        (fun D => Real.exp (-((2 * (p:ℤ) + n : ℤ) : ℝ) * D)))
  | add {H G : Ham} : Spectrum k H → Spectrum k G → Spectrum k (H+G)

variable {k : ℕ} {F : Ham} {f g : ℝ → ℝ} {ε : ℝ}

theorem Spectrum.smooth (h : Spectrum k F) : Smooth F := by
  induction h with
  | basic n p hp a b => exact smooth_tensor (Trig.basic n a b).smooth (by fun_prop)
  | add _ _ ih ik => exact ih.add ik

theorem Spectrum.of_ladder (n : ℤ) (a b : ℝ) {P : ℕ} (hP : n.natAbs + k + 1 ≤ P)
    (hg : DepthPoly (2 * (P:ℤ) + n) g) :
    Spectrum k (tensor (fun x => a * Real.cos ((n:ℝ)*x) + b * Real.sin ((n:ℝ)*x)) g) := by
  induction hg with
  | basic c m =>
    convert Spectrum.basic (k := k) n (P+m) (by omega) (a*c) (b*c) using 1
    funext x D
    unfold tensor
    push_cast
    ring_nf
  | add _ _ ih ik =>
    convert ih.add ik using 1
    funext x D
    simp only [tensor,Pi.add_apply,mul_add]

theorem trig_amplitude (n : ℤ) (a b x : ℝ) :
    |a * Real.cos ((n:ℝ)*x) + b * Real.sin ((n:ℝ)*x)| ≤ |a| + |b| := by
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _))
    (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _))

theorem trig_amplitude_jets (n : ℤ) (a b : ℝ) :
    ∃ M : ℝ, 0 < M ∧ ∀ i : ℕ, i ≤ 2 → ∀ x,
      |(deriv^[i]) (fun u => a * Real.cos ((n:ℝ)*u) + b * Real.sin ((n:ℝ)*u)) x| ≤ M := by
  let u := b*(n:ℝ)
  let v := -(a*(n:ℝ))
  let r := v*(n:ℝ)
  let s := -(u*(n:ℝ))
  let M := 1 + (|a|+|b|) + (|u|+|v|) + (|r|+|s|)
  refine ⟨M,by unfold M; positivity,fun i hi x => ?_⟩
  have h : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases h with rfl | rfl | rfl
  · apply (trig_amplitude n a b x).trans
    unfold M
    linarith [abs_nonneg u,abs_nonneg v,abs_nonneg r,abs_nonneg s]
  · rw [Function.iterate_one,trig_deriv]
    apply (trig_amplitude n u v x).trans
    unfold M
    linarith [abs_nonneg a,abs_nonneg b,abs_nonneg r,abs_nonneg s]
  · rw [Function.iterate_succ_apply',Function.iterate_one,trig_deriv,trig_deriv]
    apply (trig_amplitude n r s x).trans
    unfold M
    linarith [abs_nonneg a,abs_nonneg b,abs_nonneg u,abs_nonneg v]

/-- One real angular mode with arbitrary compact-tail depth coefficient.
The same depth polynomial controls the mixed derivative. -/
theorem spectrum_mode (k : ℕ) (n : ℤ) (a b : ℝ) (hf : ContDiff ℝ ∞ f)
    (hz : ∃ R : ℝ, ∀ D ≥ R, f D = 0) (he : 0 < ε) :
    ∃ G, Spectrum k G ∧
      Close ε (tensor (fun x => a * Real.cos ((n:ℝ)*x) + b * Real.sin ((n:ℝ)*x)) f) G := by
  let P := n.natAbs + k + 1
  have hq : 0 < 2 * (P:ℤ) + n := by unfold P; omega
  obtain ⟨M,hM,hb⟩ := trig_amplitude_jets n a b
  obtain ⟨R,hR⟩ := hz
  obtain ⟨g,hg,eg⟩ := depth_approx hq hf hR (div_pos he hM)
  refine ⟨_,Spectrum.of_ladder (k := k) n a b (P := P) le_rfl hg,?_⟩
  intro i j hij x D hD
  obtain ⟨h₀,h₁,h₂⟩ := eg D hD
  have hd : |(deriv^[j]) f D - (deriv^[j]) g D| ≤ ε / M := by
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl|rfl|rfl
    · exact h₀
    · exact h₁
    · exact h₂
  rw [jet_tensor,jet_tensor,tensor,tensor,← mul_sub,abs_mul]
  exact (mul_le_mul (hb i (by omega) x) hd (abs_nonneg _) hM.le).trans_eq
    (mul_div_cancel₀ _ hM.ne')

theorem spectrum_tensor (k : ℕ) (hg : Trig g) (hf : ContDiff ℝ ∞ f)
    (hz : ∃ R : ℝ, ∀ D ≥ R, f D = 0) (he : 0 < ε) :
    ∃ G, Spectrum k G ∧ Close ε (tensor g f) G := by
  induction hg generalizing ε with
  | basic n a b => exact spectrum_mode k n a b hf hz he
  | @add u v hu hv ih ik =>
    obtain ⟨U,hU,eU⟩ := ih (half_pos he)
    obtain ⟨V,hV,eV⟩ := ik (half_pos he)
    have h := eU.add eV (smooth_tensor hu.smooth hf) hU.smooth
      (smooth_tensor hv.smooth hf) hV.smooth
    have ht : tensor (u + v) f = tensor u f + tensor v f := by
      funext x D
      simp only [tensor,Pi.add_apply,add_mul]
    rw [add_halves,← ht] at h
    exact ⟨_,hU.add hV,h⟩

/-- A single finite sum works for every jet and the whole closed half-cylinder. -/
theorem fourier_approx (k : ℕ) {F : Ham} (h : Fourier F) {ε : ℝ} (he : 0 < ε) :
    ∃ G, Spectrum k G ∧ Close ε F G := by
  induction h generalizing ε with
  | basic hg hf hz => exact spectrum_tensor k hg hf hz he
  | add hu hv ih ik =>
    obtain ⟨U,hU,eU⟩ := ih (half_pos he)
    obtain ⟨V,hV,eV⟩ := ik (half_pos he)
    have ht := eU.add eV hu.smooth hU.smooth hv.smooth hV.smooth
    rw [add_halves] at ht
    exact ⟨_,hU.add hV,ht⟩

end SingleControl.WavePacket
