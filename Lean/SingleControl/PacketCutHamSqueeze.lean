module
public import SingleControl.PacketCutHam
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Exact squeeze and vertical lift on a whole rectangle -/
@[expose] public noncomputable section
namespace SingleControl.PacketCut
open Set Real WavePacket WavePacket.Word

def squeezeTime (θ : ℝ) := -Real.log (θ^2)

def squeezed (θ : ℝ) (z : ℝ × ℝ) : ℝ × ℝ := (θ^2*z.1, z.2/θ^2)

variable {A d R c l r θ h : ℝ}

theorem squeezeTime_pos (ht : 0 < θ) (ht' : θ < 1) : 0 < squeezeTime θ :=
  neg_pos.mpr (log_neg (by positivity) (by nlinarith))

/-- The positive time of the xD Hamiltonian contracts the angle and expands
the depth. The whole orbit segment lies in one compact core. -/
theorem squeeze (hA : A < π) (hc : c < A) (hl : d < l) (hpos : 0 < l)
    (hr : r / θ^2 < R) (ht : 0 < θ) (ht' : θ < 1) :
    ∃ H : Ham, Localized H A d R ∧
      ∀ z : ℝ × ℝ, |z.1| ≤ c → l ≤ z.2 → z.2 ≤ r → ∀ m : ℤ, ∀ u : ℝ → ℝ × ℝ,
      u 0 = z + turn m → (∀ s, HasDerivAt u (field H (u s)) s) →
      u (squeezeTime θ) = squeezed θ z + turn m ∧
      ∀ s ∈ Icc (0:ℝ) (squeezeTime θ), u s = (exp (-s)*z.1, exp s*z.2) + turn m := by
  let K := Icc (-c) c ×ˢ Icc l (r/θ^2)
  have hk : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hi : K ⊆ patch A d R \ ∅ := by
    intro z hz
    exact ⟨⟨(abs_le.mpr hz.1).trans_lt hc,hl.trans_le hz.2.1,hz.2.2.trans_lt hr⟩,
      notMem_empty _⟩
  let F : Ham := fun x D => x*D
  have hf : Smooth F := contDiff_fst.mul contDiff_snd
  have hv (z : ℝ × ℝ) : field F z = (-z.1,z.2) := by
    have hx : HasDerivAt (fun x => F x z.2) z.2 z.1 := by
      simpa only [one_mul] using (hasDerivAt_id' z.1).mul_const z.2
    have hd : HasDerivAt (F z.1) z.1 z.2 := by
      simpa only [mul_one] using (hasDerivAt_id' z.2).const_mul z.1
    simp only [field,dd,dx,hx.deriv,hd.deriv]
  obtain ⟨H,hs,hf',_⟩ := localize hA hk isClosed_empty (by simp) hi F hf
  refine ⟨H,hs,?_⟩
  intro z hx hD hD' m u hu hd
  let w (s : ℝ) : ℝ × ℝ := (exp (-s)*z.1, exp s*z.2)
  have hk' (s : ℝ) (hs' : s ∈ Icc (0:ℝ) (squeezeTime θ)) : w s ∈ K := by
    have hz := hpos.trans_le hD
    refine ⟨abs_le.mp ?_,?_,?_⟩
    · change |exp (-s)*z.1| ≤ c
      rw [abs_mul,abs_of_pos (exp_pos _)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (exp_le_one_iff.mpr (neg_nonpos.mpr hs'.1))).trans hx
    · exact hD.trans (le_mul_of_one_le_left hz.le (one_le_exp_iff.mpr hs'.1))
    · have he : exp s ≤ (θ^2)⁻¹ := by
        apply (exp_le_exp.mpr hs'.2).trans_eq
        rw [squeezeTime,exp_neg,exp_log (by positivity)]
      rw [div_eq_mul_inv,mul_comm r]
      exact mul_le_mul he hD' hz.le (by positivity)
  have hw : EqOn u (fun s => w s + turn m) (Icc (0:ℝ) (squeezeTime θ)) := by
    apply compare_path hs.smooth (by simp [hu,w]) hd
    intro s ht''
    rw [hf' _ (hk' s ht'') m,hv]
    have hx' : HasDerivAt (fun t => exp (-t)*z.1) (-(exp (-s)*z.1)) s := by
      simpa using ((hasDerivAt_id' s).neg.exp.mul_const z.1)
    have hD'' : HasDerivAt (fun t => exp t*z.2) (exp s*z.2) s :=
      (hasDerivAt_exp s).mul_const z.2
    exact (hx'.prodMk hD'').add_const (turn m)
  refine ⟨?_,fun _ h' => hw h'⟩
  have he : w (squeezeTime θ) = squeezed θ z := by
    unfold w squeezed squeezeTime
    rw [neg_neg,exp_neg,exp_log (by positivity),div_eq_mul_inv,mul_comm ((θ^2)⁻¹)]
  exact (hw (right_mem_Icc.mpr (squeezeTime_pos ht ht').le)).trans (congrArg (· + turn m) he)

/-- A vertical translation by h in unit time, generated on the core by h x.
The rectangle may be enlarged to absorb errors in the preceding word. -/
theorem lift (hA : A < π) (hc : c < A) (hl : d < l) (hr : r+h < R) (hh : 0 < h) :
    ∃ H : Ham, Localized H A d R ∧
      ∀ z : ℝ × ℝ, |z.1| ≤ c → l ≤ z.2 → z.2 ≤ r → ∀ m : ℤ, ∀ u : ℝ → ℝ × ℝ,
      u 0 = z + turn m → (∀ s, HasDerivAt u (field H (u s)) s) →
      u 1 = z + (0,h) + turn m ∧
      ∀ s ∈ Icc (0:ℝ) 1, u s = z + (0,s*h) + turn m := by
  let K := Icc (-c) c ×ˢ Icc l r
  have hk : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hi : ∀ z ∈ K, ∀ s ∈ Icc (0:ℝ) 1,
      z + s • ((0,h) : ℝ × ℝ) ∈ patch A d R ∧ z + s • ((0,h) : ℝ × ℝ) ∉ (∅ : Set (ℝ × ℝ)) := by
    intro z hz s h'
    simp only [patch,mem_ofPred_eq,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
      smul_eq_mul,mul_zero,add_zero,mem_empty_iff_false,not_false_eq_true,and_true]
    exact ⟨(abs_le.mpr hz.1).trans_lt hc,
      hl.trans_le (hz.2.1.trans (le_add_of_nonneg_right (mul_nonneg h'.1 hh.le))),
      (add_le_add hz.2.2 (mul_le_of_le_one_left hh.le h'.2)).trans_lt hr⟩
  obtain ⟨H,hs,hf,_⟩ := translation hA hk isClosed_empty (by simp) (0,h) hi
  refine ⟨H,hs,?_⟩
  intro z hx hD hD' m u hu hd
  have he := translate_path hs.smooth hu hd (hf z ⟨abs_le.mp hx,hD,hD'⟩ m)
  have ha (s) (ht : s ∈ Icc (0:ℝ) 1) : u s = z + (0,s*h) + turn m := by
    rw [he s ht,add_right_comm]
    simp [Prod.smul_mk]
  exact ⟨by simpa using ha 1 (right_mem_Icc.mpr zero_le_one),ha⟩

end SingleControl.PacketCut
