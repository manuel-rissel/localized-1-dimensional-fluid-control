module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.LocalTorusForcing

@[expose] public section

/-!
# Actual smooth scalar fields and their derivatives on the unit two-torus

A smooth scalar field here is a continuous function on the genuine quotient
torus whose pullback to the plane is smooth.  Periodic smooth planar functions
are descended through the two quotient maps, and actual planar Fréchet
derivatives descend in the same way.  Thus derivatives and their iterates are
constructed from differentiation, rather than from Fourier multipliers.
-/

noncomputable section

namespace FlowAnalysis.TorusSmooth

open TorusFourier LocalTorusForcing Concentration

abbrev Plane := ℝ × ℝ

def pullback (f : C(Torus, ℂ)) : Plane → ℂ := fun p => f (toTorus p)

abbrev SmoothScalar := {f : C(Torus, ℂ) // ContDiff ℝ (⊤ : ℕ∞) (pullback f)}

def liftSecond (g : Plane → ℂ)
    (hy : ∀ x, Function.Periodic (fun y => g (x, y)) 1)
    (x : ℝ) (y : UnitAddCircle) : ℂ := (hy x).lift y

theorem liftSecond_periodic (g : Plane → ℂ)
    (hx : ∀ y, Function.Periodic (fun x => g (x, y)) 1)
    (hy : ∀ x, Function.Periodic (fun y => g (x, y)) 1) (y : UnitAddCircle) :
    Function.Periodic (fun x => liftSecond g hy x y) 1 := by
  intro x
  refine QuotientAddGroup.induction_on y ?_
  intro t
  exact hx t x

def liftDouble (g : Plane → ℂ)
    (hx : ∀ y, Function.Periodic (fun x => g (x, y)) 1)
    (hy : ∀ x, Function.Periodic (fun y => g (x, y)) 1)
    (q : UnitAddCircle × UnitAddCircle) : ℂ :=
  (liftSecond_periodic g hx hy q.2).lift q.1

theorem continuous_liftDouble {g : Plane → ℂ} (hg : Continuous g)
    (hx : ∀ y, Function.Periodic (fun x => g (x, y)) 1)
    (hy : ∀ x, Function.Periodic (fun y => g (x, y)) 1) :
    Continuous (liftDouble g hx hy) := by
  have hq : IsOpenQuotientMap
      (Prod.map ((↑) : ℝ → UnitAddCircle) ((↑) : ℝ → UnitAddCircle)) :=
    (QuotientAddGroup.isOpenQuotientMap_mk (N := AddSubgroup.zmultiples (1 : ℝ))).prodMap
      (QuotientAddGroup.isOpenQuotientMap_mk (N := AddSubgroup.zmultiples (1 : ℝ)))
  exact hq.continuous_comp_iff.mp hg

/-- Genuine descent of a continuous lattice-periodic planar complex function. -/
def descend (g : Plane → ℂ) (hg : Continuous g)
    (hp : ∀ p n, g (p + Periodization.shift 1 n) = g p) : C(Torus, ℂ) := by
  have hx : ∀ y, Function.Periodic (fun x => g (x, y)) 1 := by
    intro y x
    simpa [Periodization.shift] using hp (x, y) (1, 0)
  have hy : ∀ x, Function.Periodic (fun y => g (x, y)) 1 := by
    intro x y
    simpa [Periodization.shift] using hp (x, y) (0, 1)
  exact ⟨fun q => liftDouble g hx hy (q 0, q 1),
    (continuous_liftDouble hg hx hy).comp
      ((continuous_apply 0).prodMk (continuous_apply 1))⟩

@[simp] theorem descend_toTorus (g : Plane → ℂ) (hg : Continuous g)
    (hp : ∀ p n, g (p + Periodization.shift 1 n) = g p) (p : Plane) :
    descend g hg hp (toTorus p) = g p := rfl

/-- The actual smooth quotient field associated with a smooth periodic function. -/
def ofPeriodic (g : Plane → ℂ) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hp : ∀ p n, g (p + Periodization.shift 1 n) = g p) : SmoothScalar :=
  ⟨descend g hg.continuous hp, hg⟩

@[simp] theorem pullback_ofPeriodic (g : Plane → ℂ) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hp : ∀ p n, g (p + Periodization.shift 1 n) = g p) :
    pullback (ofPeriodic g hg hp).val = g := rfl

/-- Real periodic functions enter the same genuine torus space by complexification. -/
def ofRealPeriodic (g : Plane → ℝ) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hp : ∀ p n, g (p + Periodization.shift 1 n) = g p) : SmoothScalar :=
  ofPeriodic (fun p => (g p : ℂ)) (Complex.ofRealCLM.contDiff.comp hg)
    (fun p n => congrArg Complex.ofReal (hp p n))

@[simp] theorem pullback_ofRealPeriodic (g : Plane → ℝ)
    (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hp : ∀ p n, g (p + Periodization.shift 1 n) = g p) :
    pullback (ofRealPeriodic g hg hp).val = fun p => (g p : ℂ) := rfl

theorem pullback_shift (f : C(Torus, ℂ)) (p : Plane) (n : Periodization.Lattice) :
    pullback f (p + Periodization.shift 1 n) = pullback f p := by
  exact congrArg f (toTorus_shift p n)

/-- Translation invariance of the actual Fréchet derivative. -/
theorem fderiv_shift {g : Plane → ℂ}
    (hp : ∀ p n, g (p + Periodization.shift 1 n) = g p)
    (p : Plane) (n : Periodization.Lattice) :
    fderiv ℝ g (p + Periodization.shift 1 n) = fderiv ℝ g p := by
  rw [← fderiv_comp_add_right]
  congr 1
  exact funext (fun x => hp x n)

/-- The actual coordinate derivative, descended after taking the planar derivative. -/
def derivative (f : SmoothScalar) (j : Fin 2) : SmoothScalar :=
  ofPeriodic
    (fun p => fderiv ℝ (pullback f.val) p (DistributionAffine2D.coordinateDirection j))
    ((ContinuousLinearMap.apply ℝ ℂ (DistributionAffine2D.coordinateDirection j)).contDiff.comp
      (f.property.fderiv_right (by simp)))
    (fun p n => congrArg (fun A : Plane →L[ℝ] ℂ =>
      A (DistributionAffine2D.coordinateDirection j)) (fderiv_shift (pullback_shift f.val) p n))

@[simp] theorem derivative_pullback (f : SmoothScalar) (j : Fin 2) :
    pullback (derivative f j).val = fun p =>
      fderiv ℝ (pullback f.val) p (DistributionAffine2D.coordinateDirection j) := rfl

/-- The first entry in a word is differentiated first. -/
def derivativeWord : SmoothScalar → List (Fin 2) → SmoothScalar
  | f, [] => f
  | f, j :: js => derivativeWord (derivative f j) js

@[simp] theorem derivativeWord_nil (f : SmoothScalar) : derivativeWord f [] = f := rfl

@[simp] theorem derivativeWord_cons (f : SmoothScalar) (j : Fin 2) (js : List (Fin 2)) :
    derivativeWord f (j :: js) = derivativeWord (derivative f j) js := rfl

theorem derivativeWord_pullback (f : SmoothScalar) (js : List (Fin 2)) :
    pullback (derivativeWord f js).val =
      directionalWord (js.map DistributionAffine2D.coordinateDirection) (pullback f.val) := by
  induction js generalizing f with
  | nil => rfl
  | cons j js ih =>
    simpa only [derivativeWord, List.map_cons, directionalWord, derivative_pullback] using
      ih (derivative f j)

/-- Real complexification commutes with all the actual derivative words. -/
theorem derivativeWord_ofRealPeriodic_pullback (g : Plane → ℝ)
    (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hp : ∀ p n, g (p + Periodization.shift 1 n) = g p) (js : List (Fin 2)) :
    pullback (derivativeWord (ofRealPeriodic g hg hp) js).val =
      fun p => ((directionalWord (js.map DistributionAffine2D.coordinateDirection) g p : ℝ) : ℂ) := by
  rw [derivativeWord_pullback, pullback_ofRealPeriodic]
  simpa only [Complex.real_smul, mul_one] using
    directionalWord_smul_const hg (1 : ℂ) (js.map DistributionAffine2D.coordinateDirection)

theorem hasDerivAt_first (f : SmoothScalar) (x y : ℝ) :
    HasDerivAt (fun t => pullback f.val (t, y))
      (pullback (derivative f 0).val (x, y)) x := by
  have h := ((f.property.differentiable (by simp)) (x, y)).hasFDerivAt.comp_hasDerivAt x
    ((hasDerivAt_id x).prodMk (hasDerivAt_const x y))
  simpa [Function.comp_def, derivative_pullback, DistributionAffine2D.coordinateDirection] using h

theorem hasDerivAt_second (f : SmoothScalar) (x y : ℝ) :
    HasDerivAt (fun t => pullback f.val (x, t))
      (pullback (derivative f 1).val (x, y)) y := by
  have h := ((f.property.differentiable (by simp)) (x, y)).hasFDerivAt.comp_hasDerivAt y
    ((hasDerivAt_const y x).prodMk (hasDerivAt_id y))
  simpa [Function.comp_def, derivative_pullback, DistributionAffine2D.coordinateDirection] using h

end FlowAnalysis.TorusSmooth
