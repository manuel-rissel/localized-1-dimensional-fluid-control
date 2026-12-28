module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.FourierGalerkinUniformBounds
public import FlowAnalysis.SobolevFourierTail

@[expose] public section

/-!
# Actual smooth-data Galerkin families with uniform all-order bounds

Compactness of the time interval bounds every prescribed force norm. Fourier
projection contracts each genuine Sobolev norm of the initial datum. These
facts discharge the input bounds in the proved all-order energy induction.
The final theorem constructs a genuine coefficient solution for every cutoff
and gives constants uniform over the whole family.
-/

noncomputable section

namespace FlowAnalysis.FourierGalerkinSmoothBounds

open Set MeasureTheory FourierLeray TorusFourier TorusSobolev RealSmoothSobolev
open FourierGalerkinSpace FourierGalerkinForms FourierGalerkinProjection FourierGalerkinEvolution
open FourierGalerkinUniformBounds PhysicalSobolevLowering

attribute [local irreducible] TorusSobolev.HasOrder
set_option maxHeartbeats 300000

/-- Canonical projected initial state; the mean is retained. -/
def initialState (S : Finset Frequency) (v : SmoothField) : Space S :=
  project S (realize 0 v).val

theorem initial_norm_le (S : Finset Frequency) (v : SmoothField)
    (hv : ∀ p, PhysicalStress.divergence (v : ℝ × ℝ → ℝ × ℝ) p = 0) (m : ℕ) :
    ‖realize m (field S (initialState S v))‖ ≤ ‖realize m v‖ := by
  unfold initialState
  rw [realize_project S m _ (RealSobolevReality.realize_isReal 0 v)
    (congrArg Subtype.val (PhysicalPhaseSpace.projection_realize 0 v hv))]
  have he : (realize 0 v).val = (realize m v).val := by
    rw [realize_underlying, realize_underlying]
  rw [he]
  exact SobolevFourierTail.truncate_norm_le (m : ℝ) _ (realize m v)

/-- A uniform bound is derived solely from fixed smooth initial data,
continuous all-order forcing, viscosity, and the time interval. -/
theorem uniform_bound {ν a b : ℝ} (hν : 0 < ν) (hab : a ≤ b)
    (f : ℝ → SmoothField)
    (hf : ∀ m, ContinuousOn (fun t => realize m (f t)) (Icc a b))
    (v : SmoothField) (hv : ∀ p, PhysicalStress.divergence (v : ℝ × ℝ → ℝ × ℝ) p = 0)
    (m : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (S : Finset Frequency) (u : ℝ → Space S),
      Solves ν f a b S u → u a = initialState S v →
      ∀ t ∈ Icc a b, ‖realize m (field S (u t))‖ ≤ K := by
  have hMb : ∀ j : ℕ, ∃ M : ℝ, ∀ t ∈ Icc a b, ‖realize j (f t)‖ ≤ M :=
    fun j => isCompact_Icc.exists_bound_of_continuousOn (hf j)
  choose M hM using hMb
  rcases FourierGalerkinUniformBounds.uniform_norm hν hab f (hf 0)
    (fun j => ‖realize j v‖) M (fun _ => norm_nonneg _) (fun j t ht => hM j t ht) m with
    ⟨K, hK, hbound⟩
  refine ⟨K, hK, ?_⟩
  intro S u hu hu₀ t ht
  exact hbound S u hu (fun j => by rw [hu₀]; exact initial_norm_le S v hv j) t ht

/-- A full family of genuine finite-dimensional solutions exists, with all
Sobolev bounds independent of the chosen Fourier cutoff. -/
theorem exists_family {ν a b : ℝ} (hν : 0 < ν) (hab : a ≤ b)
    (f : ℝ → SmoothField) (hf : ∀ m, Continuous (fun t => realize m (f t)))
    (v : SmoothField) (hv : ∀ p, PhysicalStress.divergence (v : ℝ × ℝ → ℝ × ℝ) p = 0) :
    ∃ u : (S : Finset Frequency) → ℝ → Space S,
      (∀ S, u S a = initialState S v) ∧
      (∀ S, Solves ν f a b S (u S)) ∧
      ∀ m : ℕ, ∃ K : ℝ, 0 ≤ K ∧
        ∀ S t, t ∈ Icc a b → ‖realize m (field S (u S t))‖ ≤ K := by
  have hf0 : Continuous (fun t => (realize 0 (f t)).val) :=
    underlyingZero.continuous.comp (hf 0)
  have hex : ∀ S : Finset Frequency, ∃ u : ℝ → Space S,
      u a = initialState S v ∧ Solves ν f a b S u := fun S =>
    FourierGalerkinEvolution.exists_solution S ν hν.le
      (fun t => (realize 0 (f t)).val) hf0 (initialState S v) hab
  choose u hu₀ hu using hex
  refine ⟨u, hu₀, hu, ?_⟩
  intro m
  rcases uniform_bound hν hab f (fun j => (hf j).continuousOn) v hv m with ⟨K, hK, hbound⟩
  exact ⟨K, hK, fun S t ht => hbound S (u S) (hu S) (hu₀ S) t ht⟩

end FlowAnalysis.FourierGalerkinSmoothBounds
