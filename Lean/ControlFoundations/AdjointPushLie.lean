module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.RealSmoothSobolev
public import FlowAnalysis.PeriodicForwardFlow

/-!
# Lie derivative of periodic one-forms

We identify one-forms with pairs of real components in the fixed flat
coordinates. The matrix transpose uses this coordinate pairing.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.AdjointPush

open FlowAnalysis RealSmoothSobolev PeriodicForwardFlow

abbrev Plane := ℝ × ℝ

def transpose (A : Plane →L[ℝ] Plane) (v : Plane) : Plane :=
  ((A (1,0)).1 * v.1 + (A (1,0)).2 * v.2,
   (A (0,1)).1 * v.1 + (A (0,1)).2 * v.2)

theorem contDiff_transpose {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : E → Plane →L[ℝ] Plane} {v : E → Plane}
    (hA : ContDiff ℝ (⊤ : ℕ∞) A) (hv : ContDiff ℝ (⊤ : ℕ∞) v) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x => transpose (A x) (v x)) := by
  have hu := hA.clm_apply (contDiff_const (c := ((1,0) : Plane)))
  have hw := hA.clm_apply (contDiff_const (c := ((0,1) : Plane)))
  exact ((hu.fst.mul hv.fst).add (hu.snd.mul hv.snd)).prodMk
    ((hw.fst.mul hv.fst).add (hw.snd.mul hv.snd))

def lie (Y F : SmoothField) : SmoothField :=
  ⟨fun x => fderiv ℝ (F : Plane → Plane) x ((Y : Plane → Plane) x) +
    transpose (fderiv ℝ (Y : Plane → Plane) x) ((F : Plane → Plane) x),
    (((smooth F).fderiv_right (by simp)).clm_apply (smooth Y)).add
      (contDiff_transpose ((smooth Y).fderiv_right (by simp)) (smooth F)),by
        intro x n
        dsimp only
        rw [fderiv_periodic (F : Plane → Plane) (periodic F),fderiv_periodic (Y : Plane → Plane) (periodic Y),
          periodic Y,periodic F]⟩

@[simp] theorem lie_apply (Y F : SmoothField) (x : Plane) :
    (lie Y F : Plane → Plane) x = fderiv ℝ (F : Plane → Plane) x ((Y : Plane → Plane) x) +
      transpose (fderiv ℝ (Y : Plane → Plane) x) ((F : Plane → Plane) x) := rfl

end ControlFoundations.AdjointPush
