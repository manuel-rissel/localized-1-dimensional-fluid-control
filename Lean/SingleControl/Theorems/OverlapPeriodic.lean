module
public import SingleControl.Theorems.OverlapStress
public import SingleControl.Theorems.CountingPeriodic
public import FlowAnalysis.PeriodicStationarity

/-! # Periodization, projection and curl of the local stress divergence -/

@[expose] public noncomputable section
namespace SingleControl.Theorems.Overlap
open Set FlowAnalysis ControlFoundations
open RealSmoothSobolev (SmoothField)
open PhysicalMeanZeroDensity (lerayField lerayField_mean)
open PhysicalMean (physicalMean)
open PhysicalStress (stressDivergence stressDivergence_contDiff stressDivergence_shift)
open GlobalVectorCalculus (planarCurl planarCurl_tsupport_subset)
open Periodization (periodize contDiff_periodize periodize_shift periodize_sub fderiv_periodize_apply)
open Planar.Overlap (Plane Entry)
open scoped ContDiff
attribute [local irreducible] TorusSobolev.HasOrder

variable {S : Entry → Plane → ℝ}

theorem stress_support {O : Set Plane} (he : ∀ i, tsupport (S i) ⊆ O) :
    tsupport (planarCurl (stressDivergence S)) ⊆ O := by
  refine (planarCurl_tsupport_subset _).trans ?_
  let K := tsupport (S .nn) ∪ tsupport (S .ne) ∪ tsupport (S .ee)
  have hK : IsClosed K :=
    ((isClosed_tsupport _).union (isClosed_tsupport _)).union (isClosed_tsupport _)
  refine (closure_minimal (s := Function.support (stressDivergence S)) ?_ hK).trans
    (union_subset (union_subset (he .nn) (he .ne)) (he .ee))
  intro x hx
  by_contra hn
  have h₁ : x ∉ tsupport (S .nn) := fun h => hn (.inl (.inl h))
  have h₂ : x ∉ tsupport (S .ne) := fun h => hn (.inl (.inr h))
  have h₃ : x ∉ tsupport (S .ee) := fun h => hn (.inr h)
  exact hx (by simp [stressDivergence,PhysicalStress.directional,
    fderiv_of_notMem_tsupport ℝ h₁,fderiv_of_notMem_tsupport ℝ h₂,
    fderiv_of_notMem_tsupport ℝ h₃])

/-- Divergence of the unit-period extension of the physical stress. -/
def periodicDivergence (hS : ∀ i, ContDiff ℝ ∞ (S i)) (hc : ∀ i, HasCompactSupport (S i)) :
    SmoothField :=
  ⟨stressDivergence (fun i => periodize 1 (S i)),
    stressDivergence_contDiff (fun i => contDiff_periodize zero_lt_one (hc i) (hS i)),
    stressDivergence_shift (fun i => periodize_shift 1 (S i))⟩

theorem projected_mean (hS : ∀ i, ContDiff ℝ ∞ (S i)) (hc : ∀ i, HasCompactSupport (S i)) :
    physicalMean (lerayField (periodicDivergence hS hc)) = 0 := by
  rw [lerayField_mean]
  apply (PhysicalControlMomentum.momentum_realize_zero_iff 0 _).mp
  exact ActuatorMean.stressDivergence_mean_zero 0 (fun i => periodize 1 (S i))
    (fun i => contDiff_periodize zero_lt_one (hc i) (hS i))
    (fun i => periodize_shift 1 (S i))

theorem projected_curl (hS : ∀ i, ContDiff ℝ ∞ (S i)) (hc : ∀ i, HasCompactSupport (S i)) :
    (AdjointScalar.curl (lerayField (periodicDivergence hS hc))).val =
      periodize 1 (planarCurl (stressDivergence S)) := by
  rw [AdjointScalar.curl_leray]
  change planarCurl (stressDivergence (fun i => periodize 1 (S i))) = _
  rw [funext (PeriodicStationarity.stressDivergence_periodize zero_lt_one hc hS)]
  have h₁ : HasCompactSupport (fun x => (stressDivergence S x).1) :=
    ((hc .nn).fderiv_apply ℝ (1,0)).add ((hc .ne).fderiv_apply ℝ (0,1))
  have h₂ : HasCompactSupport (fun x => (stressDivergence S x).2) :=
    ((hc .ne).fderiv_apply ℝ (1,0)).add ((hc .ee).fderiv_apply ℝ (0,1))
  have hd := stressDivergence_contDiff hS
  funext x
  change fderiv ℝ (periodize 1 (fun y => (stressDivergence S y).2)) x (1,0) -
    fderiv ℝ (periodize 1 (fun y => (stressDivergence S y).1)) x (0,1) = _
  rw [fderiv_periodize_apply zero_lt_one h₂ hd.snd,
    fderiv_periodize_apply zero_lt_one h₁ hd.fst]
  exact (congrFun (periodize_sub zero_lt_one (h₂.fderiv_apply ℝ (1,0))
      (h₁.fderiv_apply ℝ (0,1))) x).symm

end SingleControl.Theorems.Overlap
