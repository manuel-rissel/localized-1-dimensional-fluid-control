module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.InteriorProof.WallProfile
public import Planar.InteriorProof.Saturation

/-!
# Periodic returns for the two rotations

Unforced case of Lemma 4.4. Transporting the base motion gives an
affine function of the insertion time. Its endpoints belong to the
space. For the periodic rotation orbits the interval of steady
differences contains a half-turn.
-/
@[expose] public noncomputable section
namespace Planar.Interior.Shifts
open Set MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Real Topology
variable {Ω Γ : Set Plane} {E : Submodule ℝ (X Ω)} {R : Returns.Rule (X Ω)}

def phase (t : ℝ) := Complex.exp (t * Complex.I)

theorem phase_zero : phase 0 = 1 := by simp [phase]

theorem phase_arg {u : ℂ} (hu : ‖u‖ = 1) : phase u.arg = u := by
  simpa [hu,phase] using Complex.norm_mul_exp_arg_mul_I u

theorem periodic_phase (t : ℝ) : phase (t+2*π) = phase t := by
  simp [phase,add_mul,Complex.exp_add,Complex.exp_two_pi_mul_I]

/-- Endpoint evolution along the orbit starting at each phase.
The last two equations express transport of the time derivative
and of the steady differences, respectively. -/
def PeriodicEvolution (R : Returns.Rule (X Ω)) (Y : ℝ → X Ω) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ δ < π ∧ ∀ t : ℝ, ∃ U : ℝ → X Ω →L[ℝ] X Ω,
    (∀ s ∈ Icc 0 (2*π), R (Y t) (Y t) 0 (U s)) ∧
    (∀ v, U (2*π) v = v) ∧
    (∀ s : ℝ, HasDerivAt (fun q => U q (Y (t+q))) (-deriv Y t) s) ∧
    ∀ s : ℝ, |s-π| < δ → U s (Y t - Y (t+s)) = Y (t-s) - Y t

theorem affine_transport {g : ℝ → X Ω} {v : X Ω}
    (hg : ∀ s, HasDerivAt g (-v) s) (ha : g 0 ∈ E) (hb : g (2*π) ∈ E) :
    ∀ s, g s ∈ E := by
  let h := fun s : ℝ => g s + s • v
  have hd (s : ℝ) : HasDerivAt h 0 s := by
    have ha' := (hg s).add ((hasDerivAt_id' s).smul_const v)
    rw [one_smul,neg_add_cancel] at ha'
    exact ha'
  have he (s : ℝ) : g s + s • v = g 0 := by
    have heq := is_const_of_deriv_eq_zero (fun u => (hd u).differentiableAt)
      (fun u => (hd u).deriv) s 0
    simpa [h] using heq
  have hv : v ∈ E := by
    have hv' : (2*π) • v ∈ E := by
      rw [eq_sub_of_add_eq (add_comm _ _ |>.trans (he (2*π)))]
      exact E.sub_mem ha hb
    simpa only [inv_smul_smul₀ (by positivity : (2*π : ℝ) ≠ 0)] using
      E.smul_mem (2*π)⁻¹ hv'
  intro s
  rw [eq_sub_of_add_eq (he s)]
  exact E.sub_mem ha (E.smul_mem s hv)

theorem periodic_return {Y : ℝ → X Ω} (hP : Function.Periodic Y (2*π))
    (hU : PeriodicEvolution R Y) (hE : Returns.Stable R E) (h₀ : Y 0 ∈ E) :
    ∀ t : ℝ, Y t ∈ E := by
  obtain ⟨δ,hδ,hπ,hU⟩ := hU
  have step (t s : ℝ) (ht : Y t ∈ E) (hs : |s-π| < δ) : Y (t-s) ∈ E := by
    obtain ⟨U,hR,hend,hd,hdiff⟩ := hU t
    have h (q) (hq : q ∈ Icc 0 (2*π)) : U q (Y t) ∈ E :=
      hE _ _ _ _ (hR q hq) ht ht E.zero_mem _ ht
    have ha : U 0 (Y (t+0)) ∈ E := by rw [add_zero]; exact h 0 ⟨le_rfl,by positivity⟩
    have hb : U (2*π) (Y (t+2*π)) ∈ E := by rw [hend,hP]; exact ht
    have he := affine_transport hd ha hb s
    have hs' : s ∈ Icc 0 (2*π) := by
      rw [abs_lt] at hs
      constructor <;> linarith
    have hh : Y (t-s) - Y t ∈ E := by
      rw [← hdiff s hs,map_sub]
      exact E.sub_mem (h s hs') he
    simpa using E.add_mem hh ht
  have short (t a : ℝ) (ht : Y t ∈ E) (ha : |a| < δ) : Y (t+a) ∈ E := by
    have h := step (t-π) (π-a) (step t π ht (by simpa)) (by simpa [sub_sub_cancel_left])
    rw [show t-π-(π-a) = t+a-(2*π) by ring,hP.sub_eq] at h
    exact h
  intro t
  obtain ⟨n,hn⟩ := exists_nat_gt (|t|/δ)
  have hn' : (0:ℝ) < n := (div_nonneg (abs_nonneg _) hδ.le).trans_lt hn
  have ha : |t/n| < δ := by
    rw [abs_div,abs_of_pos hn',div_lt_iff₀ hn',mul_comm]
    exact (div_lt_iff₀ hδ).mp hn
  have hi (m : ℕ) : Y ((m:ℝ)*(t/n)) ∈ E := by
    induction m with
    | zero => simpa
    | succ m ih => rw [Nat.cast_succ,add_mul,one_mul]; exact short _ _ ih ha
  simpa [mul_div_cancel₀ _ hn'.ne'] using hi n

theorem circle_return {Q : ℂ → X Ω} (hU : PeriodicEvolution R (fun t => Q (phase t)))
    (hE : Returns.Stable R E) (h₁ : Q 1 ∈ E) :
    ∀ u : ℂ, ‖u‖ = 1 → Q u ∈ E := by
  intro u hu
  have h := periodic_return (fun t => congrArg Q (periodic_phase t)) hU hE
    (by simpa [phase_zero]) u.arg
  rwa [phase_arg hu] at h

end Planar.Interior.Shifts
