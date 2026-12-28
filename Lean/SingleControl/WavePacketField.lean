module
public import SingleControl.WavePacketCalculus
import Mathlib.Tactic.Ring

/-! # Hamiltonian fields and their derivatives on the lifted half-cylinder -/
@[expose] public noncomputable section
namespace SingleControl.WavePacket
open scoped ContDiff

variable {H G : Ham} {ε : ℝ}

/-- The bracket of two vector fields, with the orientation of the four-leg word. -/
def commutator (X Y : ℝ × ℝ → ℝ × ℝ) (x : ℝ × ℝ) :=
  fderiv ℝ Y x (X x) - fderiv ℝ X x (Y x)

theorem field_zero : field 0 = 0 := by
  funext z
  simp [field,dd,dx]

theorem field_add (h : Smooth H) (k : Smooth G) :
    field (H+G) = field H + field G := by
  funext z
  apply Prod.ext <;> simp [field,dd_add h k,dx_add h k, add_comm]

theorem field_scale (H : Ham) (c : ℝ) :
    field (fun x D => c * H x D) = c • field H := by
  funext z
  apply Prod.ext <;> simp [field,dx,dd,deriv_const_mul_field]

theorem Smooth.field_smooth (h : Smooth H) : ContDiff ℝ ∞ (field H) :=
  (ContDiff.neg h.dd).prodMk h.dx

theorem differential (h : Smooth H) (z v : ℝ × ℝ) :
    fderiv ℝ (fun y : ℝ × ℝ => H y.1 y.2) z v =
      v.1 * dx H z.1 z.2 + v.2 * dd H z.1 z.2 := by
  have hv : v = v.1 • ((1,0) : ℝ × ℝ) + v.2 • ((0,1) : ℝ × ℝ) := by
    ext <;> simp
  rw [h.horiz,h.vert]
  calc
    _ = fderiv ℝ (fun y : ℝ × ℝ => H y.1 y.2) z
          (v.1 • ((1,0) : ℝ × ℝ) + v.2 • ((0,1) : ℝ × ℝ)) := congrArg _ hv
    _ = _ := by rw [map_add,map_smul,map_smul]; rfl

theorem field_deriv (h : Smooth H) (z v : ℝ × ℝ) :
    fderiv ℝ (field H) z v =
      (-(v.1 * dx (dd H) z.1 z.2 + v.2 * dd (dd H) z.1 z.2),
        v.1 * dx (dx H) z.1 z.2 + v.2 * dx (dd H) z.1 z.2) := by
  have hd := (ContDiff.differentiable h.dd (by simp) z).hasFDerivAt
  have hx := (ContDiff.differentiable h.dx (by simp) z).hasFDerivAt
  have ht : fderiv ℝ (field H) z v =
      (-fderiv ℝ (fun y : ℝ × ℝ => dd H y.1 y.2) z v,
        fderiv ℝ (fun y : ℝ × ℝ => dx H y.1 y.2) z v) :=
    DFunLike.congr_fun (hd.neg.prodMk hx).fderiv v
  rw [ht,differential h.dd,differential h.dx,mixed h]

theorem dx_mul (h : Smooth H) (k : Smooth G) :
    dx (H*G) = dx H * G + H * dx G := by
  funext x D
  exact (((h.horizontal D).differentiable (by simp) x).hasDerivAt.mul
    ((k.horizontal D).differentiable (by simp) x).hasDerivAt).deriv

theorem dd_mul (h : Smooth H) (k : Smooth G) :
    dd (H*G) = dd H * G + H * dd G := by
  funext x D
  exact (((h.vertical x).differentiable (by simp) D).hasDerivAt.mul
    ((k.vertical x).differentiable (by simp) D).hasDerivAt).deriv

/-- The Hamiltonian evaluation of each Poisson bracket gives precisely
the commutator of the two evaluated fields, including its sign. -/
theorem field_bracket (h : Smooth H) (k : Smooth G) :
    field (bracket H G) = commutator (field H) (field G) := by
  have ha := h.dx.mul k.dd
  have hb := h.dd.mul k.dx
  have hx : dx (bracket H G) = dx (dx H * dd G) - dx (dd H * dx G) := jet_sub ha hb 1 0
  have hd : dd (bracket H G) = dd (dx H * dd G) - dd (dd H * dx G) := jet_sub ha hb 0 1
  funext z
  rw [commutator,field_deriv k,field_deriv h]
  apply Prod.ext <;>
    simp only [field,Prod.fst_sub,Prod.snd_sub,hx,hd,dd_mul h.dx k.dd,dd_mul h.dd k.dx,
      dx_mul h.dx k.dd,dx_mul h.dd k.dx,mixed h,mixed k,Pi.sub_apply,Pi.add_apply,Pi.mul_apply] <;>
    ring

theorem Close.field_bound (e : Close ε H G) {z : ℝ × ℝ} (hz : 0 ≤ z.2) :
    ‖field H z - field G z‖ ≤ ε := by
  rw [Prod.norm_def,max_le_iff,Prod.fst_sub,Prod.snd_sub,Real.norm_eq_abs,Real.norm_eq_abs]
  unfold field
  simp only [neg_sub_neg,abs_sub_comm (dd G _ _)]
  exact ⟨e 0 1 (by decide) _ _ hz,e 1 0 (by decide) _ _ hz⟩

theorem line_error {a b c d : ℝ} (v : ℝ × ℝ) (h : |a-c| ≤ ε) (k : |b-d| ≤ ε) :
    |v.1*a + v.2*b - (v.1*c + v.2*d)| ≤ 2*ε*‖v‖ := by
  rw [add_sub_add_comm,← mul_sub,← mul_sub]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,show 2*ε*‖v‖ = ‖v‖*ε + ‖v‖*ε by ring]
  have h₁ : |v.1| ≤ ‖v‖ := by rw [← Real.norm_eq_abs]; exact norm_fst_le _
  have h₂ : |v.2| ≤ ‖v‖ := by rw [← Real.norm_eq_abs]; exact norm_snd_le _
  exact add_le_add (mul_le_mul h₁ h (abs_nonneg _) (norm_nonneg _))
    (mul_le_mul h₂ k (abs_nonneg _) (norm_nonneg _))

/-- The product norm is the maximum norm. The derivative estimate is in
operator norm, with the factor two from the row sums. -/
theorem Close.field_deriv_bound (e : Close ε H G) (h : Smooth H) (k : Smooth G)
    {z : ℝ × ℝ} (hz : 0 ≤ z.2) :
    ‖fderiv ℝ (field H) z - fderiv ℝ (field G) z‖ ≤ 2*ε := by
  have he := (norm_nonneg _).trans (e.field_bound hz)
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg zero_le_two he) ?_
  intro v
  rw [sub_apply,field_deriv h,field_deriv k,
    Prod.norm_def,max_le_iff,Prod.fst_sub,Prod.snd_sub,Real.norm_eq_abs,Real.norm_eq_abs]
  constructor
  · rw [neg_sub_neg,abs_sub_comm]
    exact line_error v (e 1 1 (by decide) _ _ hz) (e 0 2 (by decide) _ _ hz)
  · exact line_error v (e 2 0 (by decide) _ _ hz) (e 1 1 (by decide) _ _ hz)

end SingleControl.WavePacket
