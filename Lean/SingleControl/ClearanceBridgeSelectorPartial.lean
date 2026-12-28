module
public import SingleControl.ClearanceBridgeVary

/-! # Directional derivatives of the boundary extensions -/

@[expose] public noncomputable section
namespace SingleControl.ClearanceBridge.Vary
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff Topology InnerProductSpace

open SingleControl.Reversal SingleControl.Cone.Transition

open SingleControl.SignedRealization (Law)
open SingleControl.Cone.Rough Planar.ArcControl Metric

variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p : Densities c} {I : Law p}
  {dom : Domain Ω Γ} {Y : H Ω} {A : Type} [TopologicalSpace A]
  {D : Set (A × Plane)} {W U : A → Plane → Plane} {l v : A → Cut.Passage Ω}
  {S : A → ℝ} {ε δ t T : ℝ}

variable {g k : Leg dom p Y I} {F : A → Leg dom p Y I} {i j : A} {x y : Plane}


def partialAt (v : Plane) (f : Plane → ℝ) (x : Plane) := fderiv ℝ f x v

variable {f g : Plane → ℝ} {a : ℝ → ℝ}

theorem partial_smooth (v : Plane) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (partialAt v f) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

theorem partial_mul (v : Plane) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    partialAt v (f*g) = f * partialAt v g + g * partialAt v f := by
  funext x
  simp only [partialAt,Pi.add_apply,Pi.mul_apply,fderiv_mul
    (hf.differentiable (by simp) x) (hg.differentiable (by simp) x),
    add_apply,smul_apply,smul_eq_mul]

theorem partial_add (v : Plane) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    partialAt v (f+g) = partialAt v f + partialAt v g := by
  funext x
  simp only [partialAt,Pi.add_apply,fderiv_add
    (hf.differentiable (by simp) x) (hg.differentiable (by simp) x),add_apply]

theorem partial_comp (v : Plane) (ha : ContDiff ℝ ∞ a) (hf : ContDiff ℝ ∞ f) :
    partialAt v (a ∘ f) = (deriv a ∘ f) * partialAt v f := by
  funext x
  have h := ((ha.differentiable (by simp) (f x)).hasDerivAt.comp_hasFDerivAt x
    (hf.differentiable (by simp) x).hasFDerivAt).fderiv
  simp only [partialAt,h,Pi.mul_apply,Function.comp_apply,smul_apply,smul_eq_mul]

theorem partial_twice (v : Plane) (hf : ContDiff ℝ ∞ f) (x : Plane) :
    partialAt v (partialAt v f) x = fderiv ℝ (fderiv ℝ f) x v v := by
  have h := (hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
  change fderiv ℝ (fun y => fderiv ℝ f y v) x v = _
  rw [fderiv_clm_apply h (differentiableAt_const v)]
  simp

theorem partial_sub (v : Plane) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    partialAt v (f-g) = partialAt v f - partialAt v g := by
  funext x
  simp only [partialAt,Pi.sub_apply,fderiv_sub
    (hf.differentiable (by simp) x) (hg.differentiable (by simp) x),sub_apply]

theorem partial_lap (hf : ContDiff ℝ ∞ f) (x : Plane) :
    planarLap f x =
      partialAt (1,0) (partialAt (1,0) f) x + partialAt (0,1) (partialAt (0,1) f) x := by
  rw [partial_twice _ hf,partial_twice _ hf]
  rfl

theorem lap_sub (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x : Plane) :
    planarLap (f - g) x = planarLap f x - planarLap g x := by
  rw [partial_lap (f := f-g) (hf.sub hg)]
  simp only [partial_lap hf,partial_lap hg,
    partial_sub _ hf hg,partial_sub _ (partial_smooth _ hf) (partial_smooth _ hg),
    Pi.sub_apply]
  ring

theorem gradient_sub (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x : Plane) :
    gradient (f - g) x = gradient f x - gradient g x := by
  ext r
  fin_cases r <;> simp [fderiv_sub (hf.differentiable (by simp) x)
    (hg.differentiable (by simp) x)]

end SingleControl.ClearanceBridge.Vary
