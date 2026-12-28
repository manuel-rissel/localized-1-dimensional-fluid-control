module
public import Boundary.HalfDivergence
public import Boundary.Transit
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Planar flux under a smooth change of variables

The cofactor formula is polynomial in the first derivatives of the
chart. Differentiating it cancels the mixed second derivatives, leaving
the signed Jacobian times the original divergence.
-/

@[expose] public noncomputable section
namespace LocalizedBoundary.Green
open Spatial Set
open scoped ContDiff

def piola (B X : Plane → Plane) (z : Plane) : Plane :=
  ((X (B z)).1 * (fderiv ℝ B z (0,1)).2 - (X (B z)).2 * (fderiv ℝ B z (0,1)).1,
   (X (B z)).2 * (fderiv ℝ B z (1,0)).1 - (X (B z)).1 * (fderiv ℝ B z (1,0)).2)

theorem smooth_piola {B X : Plane → Plane} (hb : ContDiff ℝ ∞ B) (hx : ContDiff ℝ ∞ X) :
    ContDiff ℝ ∞ (piola B X) := by
  have h := hx.comp hb
  have hd (v : Plane) := (hb.fderiv_right (m := ∞) (by simp)).clm_apply (contDiff_const (c := v))
  exact ((h.fst.mul (hd (0,1)).snd).sub (h.snd.mul (hd (0,1)).fst)).prodMk
    ((h.snd.mul (hd (1,0)).fst).sub (h.fst.mul (hd (1,0)).snd))

theorem div_piola {B X : Plane → Plane} (hb : ContDiff ℝ ∞ B) (hx : ContDiff ℝ ∞ X)
    (z : Plane) : div (piola B X) z = (fderiv ℝ B z).det * div X (B z) := by
  have h := ((hx.differentiable (by simp) (B z)).hasFDerivAt).comp z
    (hb.differentiable (by simp) z).hasFDerivAt
  have hd (v : Plane) := ((hb.fderiv_right (m := ∞) (by simp)).differentiable
    (by simp) z).hasFDerivAt.clm_apply (hasFDerivAt_const v z)
  have hdπ := ((h.fst.mul (hd (0,1)).snd).sub (h.snd.mul (hd (0,1)).fst)).prodMk
    ((h.snd.mul (hd (1,0)).fst).sub (h.fst.mul (hd (1,0)).snd))
  have hsym := (hb.contDiffAt (x := z)).isSymmSndFDerivAt (by simp) (1,0) (0,1)
  have expand (v : Plane) : fderiv ℝ X (B z) v =
      v.1 • fderiv ℝ X (B z) (1,0) + v.2 • fderiv ℝ X (B z) (0,1) := by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    ext <;> simp
  have hdet : (fderiv ℝ B z).det = Transit.area (fderiv ℝ B z (1,0)) (fderiv ℝ B z (0,1)) :=
    Transit.det_columns _
  rw [hdet]
  unfold div
  have hei : fderiv ℝ (piola B X) z = _ := hdπ.fderiv
  rw [hei]
  simp [hsym,Transit.area]
  rw [expand (fderiv ℝ B z (1,0)), expand (fderiv ℝ B z (0,1))]
  simp
  ring

end LocalizedBoundary.Green
