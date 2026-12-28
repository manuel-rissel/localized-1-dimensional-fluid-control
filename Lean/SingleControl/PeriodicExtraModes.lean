module
public import ControlFoundations.PhysicalMatching
public import ControlFoundations.SobolevNorm

/-! # Fourier observations in physical coordinates -/

@[expose] public noncomputable section
namespace SingleControl.PeriodicExtra
open FlowAnalysis ControlFoundations ControlFoundations.Registry
open SobolevNorm (frequency coefficient_eq)
open FourierLeray (Coefficient Frequency)

/-- One observable records both vector components and both complex parts. -/
def mode (k : ℤ × ℤ) : L2 →L[ℝ] Coefficient :=
  ((lp.evalCLM ℂ (fun _ : Frequency => Coefficient) 2 (frequency k)).comp
    (TorusFourier.fourier.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (PeriodL2.pullback period_pos).toContinuousLinearEquiv.toContinuousLinearMap)).restrictScalars ℝ

theorem mode_apply (x : L2) (k : ℤ × ℤ) (i : Fin 2) : mode k x i = coeff x k i := by
  rw [← coefficient_eq]
  exact congrArg (fun v : Coefficient => v i)
    (PeriodL2.coefficient_pullback period_pos x (frequency k)).symm

theorem zeroth (x : L2) : coeff x 0 = mean x := by
  funext i
  have he : frequency 0 = 0 := by ext j; fin_cases j <;> rfl
  rw [← coefficient_eq,he]
  exact congrArg (fun v : Coefficient => v i) (PeriodL2.coefficient_zero period_pos x)

theorem forced_mode (x y : L2) (s : ℝ) (k : ℤ × ℤ) (i : Fin 2) :
    coeff (x + s • y) k i = coeff x k i + s • coeff y k i := by
  rw [← mode_apply,← mode_apply x,← mode_apply y,map_add,map_smul]
  rfl

/-- Identify a finite family of Fourier coefficients with real coordinates. -/
def modes (S : Finset (ℤ × ℤ)) :
    L2 →L[ℝ] (Fin (Module.finrank ℝ (↥S → Coefficient)) → ℝ) :=
  (Module.finBasis ℝ (↥S → Coefficient)).equivFun.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun k : ↥S => mode k.val)

theorem modes_eq_iff {S : Finset (ℤ × ℤ)} {x y : L2} :
    modes S x = modes S y ↔ ∀ k ∈ S, coeff x k = coeff y k := by
  let e := (Module.finBasis ℝ (↥S → Coefficient)).equivFun.toContinuousLinearEquiv
  change e (fun k : ↥S => mode k.val x) = e (fun k : ↥S => mode k.val y) ↔ _
  rw [e.injective.eq_iff]
  constructor
  · intro h k hk
    have he : mode k x = mode k y := congrFun h ⟨k,hk⟩
    funext i
    rw [← mode_apply,← mode_apply,he]
  · intro h
    funext k
    ext1 i
    rw [mode_apply,mode_apply,h k.val k.property]

end SingleControl.PeriodicExtra
