module

public import Planar.Linearised.Restart
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving

/-! # L² transport by continuous two-time flows -/
@[expose] public noncomputable section
namespace Planar.Linearised
open Set MeasureTheory Filter
variable {S : ℝ} {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
  [BorelSpace X] [R1Space X] {μ : Measure X}
local notation "I" => Time S
set_option maxHeartbeats 1300000

/-- The convention is that Φ s t x is the position at s of a particle
which is at x at t. -/
structure Flow (S : ℝ) (μ : Measure X) where
  time : 0 ≤ S
  Φ : Time S → Time S → C(X,X)
  joint : Continuous (fun p : Time S × Time S => Φ p.1 p.2)
  area : ∀ t s, MeasurePreserving (Φ t s) μ μ
  identity : ∀ t x, Φ t t x = x
  compose : ∀ t r s x, Φ t r (Φ r s x) = Φ t s x

namespace Flow
variable [μ.InnerRegularCompactLTTop] [IsLocallyFiniteMeasure μ] (F : Flow S μ)

def transport : Kernel S (Lp ℝ 2 μ) where
  time := F.time
  op t s := (Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 2) ℝ (F.Φ s t)
    (F.area s t)).toContinuousLinearMap
  strong := (continuous_snd : Continuous (fun z : (I × I) × Lp ℝ 2 μ => z.2)).compMeasurePreservingLp
    (F.joint.comp (continuous_fst.snd.prodMk continuous_fst.fst))
    (fun z => F.area z.1.2 z.1.1) (by norm_num)
  bound := 1
  nonneg := zero_le_one
  estimate t s := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro f
    rw [one_mul]
    exact ((Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 2) ℝ (F.Φ s t)
      (F.area s t)).norm_map f).le

theorem formula (t s : I) (f : Lp ℝ 2 μ) :
    ⇑(F.transport.op t s f) =ᵐ[μ] ⇑f ∘ F.Φ s t :=
  Lp.coeFn_compMeasurePreserving f (F.area s t)

theorem isometry (t s : I) (f : Lp ℝ 2 μ) : ‖F.transport.op t s f‖ = ‖f‖ :=
  (Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 2) ℝ (F.Φ s t) (F.area s t)).norm_map f

theorem laws : F.transport.Transport := by
  constructor
  · intro t f
    apply Lp.ext
    exact (F.formula t t f).trans (.of_forall fun x => by simp [F.identity])
  · intro t r s f
    apply Lp.ext
    refine (F.formula t r _).trans (EventuallyEq.trans ?_ (F.formula t s f).symm)
    refine ((F.formula r s f).comp_tendsto
      (F.area r t).quasiMeasurePreserving.tendsto_ae).trans ?_
    exact .of_forall fun x => by simp only [Function.comp_apply,F.compose]

theorem integral_eq (t s : I) (f : Lp ℝ 2 μ) :
    (∫ x, F.transport.op t s f x ∂μ) = ∫ x, f x ∂μ := by
  let e : X ≃ᵐ X := {
    toFun := F.Φ s t
    invFun := F.Φ t s
    left_inv := fun x => by rw [F.compose,F.identity]
    right_inv := fun x => by rw [F.compose,F.identity]
    measurable_toFun := (F.area s t).measurable
    measurable_invFun := (F.area t s).measurable }
  exact (integral_congr_ae (F.formula t s f)).trans
    ((F.area s t).integral_comp e.measurableEmbedding (⇑f))

end Flow
end Planar.Linearised
