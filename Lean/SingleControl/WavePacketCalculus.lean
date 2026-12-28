module
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! # Real Hamiltonians on the angular lift

The level is a parameter. The derivatives below never differentiate it.
The order in a jet is depth first, then angle. Smoothness gives the reverse order.
-/
@[expose] public noncomputable section
namespace SingleControl.WavePacket

open scoped ContDiff

abbrev Ham := ℝ → ℝ → ℝ

def Smooth (H : Ham) := ContDiff ℝ ∞ (fun z : ℝ × ℝ => H z.1 z.2)

def dx (H : Ham) (x D : ℝ) := deriv (fun y => H y D) x
def dd (H : Ham) (x D : ℝ) := deriv (H x) D
def field (H : Ham) (z : ℝ × ℝ) := (-dd H z.1 z.2, dx H z.1 z.2)
def bracket (H G : Ham) : Ham := dx H * dd G - dd H * dx G

def jet (i j : ℕ) (H : Ham) : Ham := (dx^[i]) ((dd^[j]) H)
def tensor (g f : ℝ → ℝ) (x D : ℝ) := g x * f D

/-- Uniform coordinate bounds on the closed half-cylinder, including the wall. -/
def Close (ε : ℝ) (H G : Ham) : Prop :=
  ∀ i j : ℕ, i+j ≤ 2 → ∀ x D : ℝ, 0 ≤ D → |jet i j H x D - jet i j G x D| ≤ ε

variable {H G : Ham} {g f : ℝ → ℝ} {a b : ℝ}

theorem Smooth.add (h : Smooth H) (k : Smooth G) : Smooth (H + G) := ContDiff.add h k
theorem Smooth.sub (h : Smooth H) (k : Smooth G) : Smooth (H - G) := ContDiff.sub h k
theorem Smooth.mul (h : Smooth H) (k : Smooth G) : Smooth (H * G) := ContDiff.mul h k

theorem Smooth.scale (h : Smooth H) (c : ℝ) : Smooth (fun x D => c * H x D) :=
  ContDiff.mul contDiff_const h

theorem smooth_tensor (hg : ContDiff ℝ ∞ g) (hf : ContDiff ℝ ∞ f) : Smooth (tensor g f) :=
  (hg.comp contDiff_fst).mul (hf.comp contDiff_snd)

theorem Smooth.horizontal (h : Smooth H) (D : ℝ) : ContDiff ℝ ∞ (fun x => H x D) :=
  ContDiff.comp h (contDiff_id.prodMk contDiff_const)

theorem Smooth.vertical (h : Smooth H) (x : ℝ) : ContDiff ℝ ∞ (H x) :=
  by
    have k := ContDiff.comp h (show ContDiff ℝ ∞ (fun y : ℝ => (x,y)) from contDiff_const.prodMk contDiff_id)
    exact k

def column (v : ℝ × ℝ) (H : Ham) (z : ℝ × ℝ) :=
  fderiv ℝ (fun y : ℝ × ℝ => H y.1 y.2) z v

theorem Smooth.col (h : Smooth H) (v : ℝ × ℝ) : ContDiff ℝ ∞ (column v H) :=
  (ContDiff.fderiv_right h (m := ∞) (by simp)).clm_apply contDiff_const

theorem Smooth.horiz (h : Smooth H) (x D : ℝ) : dx H x D = column (1,0) H (x,D) :=
  by
    have hd : HasDerivAt (fun u => H u D) (column (1,0) H (x,D)) x :=
      (ContDiff.differentiable h (by simp) (x,D)).hasFDerivAt.comp_hasDerivAt (f := fun u : ℝ => (u,D)) x
        ((hasDerivAt_id' x).prodMk (hasDerivAt_const x D))
    exact hd.deriv

theorem Smooth.vert (h : Smooth H) (x D : ℝ) : dd H x D = column (0,1) H (x,D) :=
  ((ContDiff.differentiable h (by simp) (x,D)).hasFDerivAt.comp_hasDerivAt D
    ((hasDerivAt_const D x).prodMk (hasDerivAt_id' D))).deriv

theorem Smooth.dx (h : Smooth H) : Smooth (WavePacket.dx H) := by
  unfold Smooth
  simp_rw [h.horiz]
  exact h.col _

theorem Smooth.dd (h : Smooth H) : Smooth (WavePacket.dd H) := by
  unfold Smooth
  simp_rw [h.vert]
  exact h.col _

theorem Smooth.bracket (h : Smooth H) (k : Smooth G) : Smooth (WavePacket.bracket H G) :=
  (h.dx.mul k.dd).sub (h.dd.mul k.dx)

theorem Smooth.columns (h : Smooth H) (v w z : ℝ × ℝ) :
    fderiv ℝ (column w H) z v =
      fderiv ℝ (fderiv ℝ (fun y : ℝ × ℝ => H y.1 y.2)) z v w := by
  have hd := ((ContDiff.fderiv_right h (m := ∞) (by simp)).differentiable (by simp) z).hasFDerivAt
  have he := hd.clm_apply (hasFDerivAt_const (x := z) (c := w))
  simpa [column] using! DFunLike.congr_fun he.fderiv v

theorem mixed (h : Smooth H) : dd (dx H) = dx (dd H) := by
  funext x D
  rw [h.dx.vert, h.dd.horiz]
  have hs : IsSymmSndFDerivAt ℝ (fun z : ℝ × ℝ => H z.1 z.2) (x,D) :=
    (ContDiff.contDiffAt h).isSymmSndFDerivAt (by simp)
  unfold column
  simp_rw [h.horiz,h.vert]
  exact (h.columns _ _ _).trans ((hs _ _).trans (h.columns _ _ _).symm)

theorem smooth_row (h : Smooth H) (j : ℕ) : Smooth ((dd^[j]) H) := by
  induction j with
  | zero => exact h
  | succ j ih => rw [Function.iterate_succ_apply']; exact ih.dd

theorem smooth_jet (h : Smooth H) (i j : ℕ) : Smooth (jet i j H) := by
  unfold jet
  induction i with
  | zero => exact smooth_row h j
  | succ i ih => rw [Function.iterate_succ_apply']; exact ih.dx

theorem row_dx (h : Smooth H) (j : ℕ) : (dd^[j]) (dx H) = dx ((dd^[j]) H) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', ih, mixed (smooth_row h j),
      Function.iterate_succ_apply']

theorem dx_add (h : Smooth H) (k : Smooth G) : dx (H+G) = dx H + dx G := by
  funext x D
  exact (((h.horizontal D).differentiable (by simp) x).hasDerivAt.add
    ((k.horizontal D).differentiable (by simp) x).hasDerivAt).deriv

theorem dd_add (h : Smooth H) (k : Smooth G) : dd (H+G) = dd H + dd G := by
  funext x D
  exact (((h.vertical x).differentiable (by simp) D).hasDerivAt.add
    ((k.vertical x).differentiable (by simp) D).hasDerivAt).deriv

theorem jet_add (h : Smooth H) (k : Smooth G) (i j : ℕ) :
    jet i j (H+G) = jet i j H + jet i j G := by
  unfold jet
  induction i with
  | zero =>
    simp only [Function.iterate_zero_apply]
    induction j with
    | zero => rfl
    | succ j ih =>
      simp only [Function.iterate_succ_apply', ih, dd_add (smooth_row h j) (smooth_row k j)]
  | succ i ih =>
    simp only [Function.iterate_succ_apply', ih]
    exact dx_add (smooth_jet h i j) (smooth_jet k i j)

theorem jet_scale (H : Ham) (a : ℝ) (i j : ℕ) :
    jet i j (fun x D => a * H x D) = fun x D => a * jet i j H x D := by
  unfold jet
  induction i with
  | zero =>
    simp only [Function.iterate_zero_apply]
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
      funext x D
      simp only [dd, deriv_const_mul_field]
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    funext x D
    simp only [dx, deriv_const_mul_field]

theorem jet_sub (h : Smooth H) (k : Smooth G) (i j : ℕ) :
    jet i j (H-G) = jet i j H - jet i j G := by
  rw [show H-G = H + (fun x D => (-1:ℝ) * G x D) by funext x D; simp [sub_eq_add_neg],
    jet_add h (k.scale _),jet_scale]
  funext x D
  simp [sub_eq_add_neg]

theorem jet_tensor (g f : ℝ → ℝ) (i j : ℕ) :
    jet i j (tensor g f) = tensor ((deriv^[i]) g) ((deriv^[j]) f) := by
  unfold jet
  induction i with
  | zero =>
    simp only [Function.iterate_zero_apply]
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
      funext x D
      unfold dd tensor
      rw [deriv_const_mul_field]
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    funext x D
    simp only [dx, tensor, deriv_mul_const_field]

theorem Close.trans {F : Ham} (h : Close a H G) (k : Close b G F) : Close (a+b) H F := by
  intro i j hij x D hD
  exact (abs_sub_le _ (jet i j G x D) _).trans
    (add_le_add (h i j hij x D hD) (k i j hij x D hD))

theorem Close.add {P Q : Ham} (h : Close a H G) (k : Close b P Q)
    (hh : Smooth H) (hg : Smooth G) (hp : Smooth P) (hq : Smooth Q) :
    Close (a+b) (H+P) (G+Q) := by
  intro i j hij x D hD
  rw [jet_add hh hp, jet_add hg hq]
  simp only [Pi.add_apply]
  rw [add_sub_add_comm]
  exact (abs_add_le _ _).trans (add_le_add (h i j hij x D hD) (k i j hij x D hD))

end SingleControl.WavePacket
