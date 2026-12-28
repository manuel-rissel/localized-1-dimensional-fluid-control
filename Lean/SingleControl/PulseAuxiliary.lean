module

public import SingleControl.PulsePiecewise
public import SingleControl.PulseJumpSum
public import SingleControl.PulseResidualLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Variation in the dual energy space on the whole pulse train

We use the tested integrated equation with the actual drift, nonlinear
residual, and the two velocity changes at each slot endpoint. All
constants in the hypotheses can be enlarged to a common C. Only the
background rate requires a separate time-integral estimate.
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Cartesian
open Set Real Filter Topology MeasureTheory
open LocalizedBoundary LocalizedBoundary.Spatial
open scoped InnerProductSpace

variable {A Γ : Set Plane} {ι : Type*} [Fintype ι]
  {p : ι → Slot} {T Δ h C : ℝ} {dom : Domain (interior A) Γ}

local notation "U" => (Scalar (interior A))
local notation "V" => (H (interior A))

/-- Auxiliary vorticity Z excludes the passive packet during a pulse.
The three entries of a jump are the old sample, its transport, and the
incoming packet. In the ordinary case transport is the identity. -/
structure Auxiliary (dom : Domain (interior A) Γ) (T Δ h C : ℝ) (p : ι → Slot)
    (Z : ℝ → U) where
  S : ι → ℝ
  P : ι → ℝ → U
  Y : ℝ → V
  W : V
  old : ι → U
  moved : ι → U
  incoming : ι → U
  packed : Packed T Δ p
  weights : Weights h C C p S
  small : C*h ≤ 1
  measurable : AEStronglyMeasurable Z (volume.restrict (Icc 0 T))
  samples : ∀ i, ∀ᵐ t ∂volume.restrict (Flux.times (p i).stop (p i).r), ‖Z t‖ ≤ S i
  driftBound : ∀ᵐ x ∂volume.restrict (interior A), ‖W x‖ ≤ C
  residual : ∀ i, Flux.Bounds dom (P i) Z Y (p i).r (p i).stop (S i) C
  displacement : ∀ i, ‖recover dom (moved i-old i)‖ ≤ C*h*S i
  packet : ∀ i, PhysicalBounds dom (p i).r C (incoming i)
  law : ∀ w : U, ∃ (b : ℝ → ℝ) (G : V),
    IntegrableOn b (Icc 0 T) ∧ (∫ t in Icc 0 T, ‖b t‖) ≤ C*‖w‖ ∧
    turnField (interior A) G = recover dom w ∧
    CoefficientLaw T (fun t => ⟪recover dom (Z t),recover dom w⟫_ℝ)
      b p (fun i => Flux.total dom (p i) (P i) Z Y W) G
      (jumpPair dom old moved incoming w)

def fluxCost (C : ℝ) : ℝ := C*(C*(2*C)) + C*(C*(3*C))

def variationCost (dom : Domain (interior A) Γ) (C : ℝ) (w : U) : ℝ :=
  C*‖w‖ + (fluxCost C*‖recover dom w‖ + jumpCost dom C C C C w)

theorem variationCost_nonneg (dom : Domain (interior A) Γ) (hC : 0 ≤ C) (w : U) :
    0 ≤ variationCost dom C w := by
  unfold variationCost fluxCost jumpCost
  positivity

theorem Auxiliary.variation {Z : ℝ → Scalar (interior A)} (q : Auxiliary dom T Δ h C p Z) (w : U) :
    Variation T (variationCost dom C w) (fun t => ⟪recover dom (Z t),recover dom w⟫_ℝ) := by
  obtain ⟨b,G,hi,hb,hg,he⟩ := q.law w
  have hC := q.weights.factor
  have hm (i : ι) : AEStronglyMeasurable Z
      (volume.restrict (Flux.times (p i).stop (p i).r)) :=
    q.measurable.mono_set (slot_in_time q.packed i)
  have ht := Flux.sum_total q.weights hC q.residual hC q.driftBound hm q.samples
  have hh : √√(C*h) ≤ 1 :=
    (sqrt_le_sqrt (sqrt_le_sqrt q.small)).trans_eq (by simp)
  have hn : ‖recover dom w‖ = ‖G‖ := by
    rw [← hg]
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← real_inner_self_eq_norm_sq,turnField_inner,real_inner_self_eq_norm_sq]
  unfold variationCost
  rw [hn]
  apply he.variation q.packed hi hb
    (fun i => ((q.residual i).total_bound hC q.driftBound (hm i) (q.samples i)).1) _
    (q.weights.sum_jump hC hC q.displacement q.packet w)
  exact ht.trans (add_le_add le_rfl (mul_le_of_le_one_right (by positivity) hh))

end SingleControl.Pulse.Cartesian
