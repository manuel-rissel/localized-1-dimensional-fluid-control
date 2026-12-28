module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.FourierControl.Density

/-! # The lattice criterion implies physical controllability with both real phases -/

@[expose] public noncomputable section
namespace Planar.FourierControl
open Set Filter MeasureTheory FlowAnalysis ControlFoundations Planar.Fourier
open RealSmoothSobolev (SmoothField realize smooth periodic)
open Planar.FourierInteraction
open ControlFoundations.Registry (period period_pos)
open FourierLeray (Frequency Coefficient)
open TorusFourier (fourier TorusL2)
open PhysicalPhaseSpace (solenoidalFields)
open scoped Topology ContDiff ComplexConjugate
attribute [local irreducible] TorusSobolev.HasOrder
set_option maxHeartbeats 1500000

open TorusSobolev CoreTransportSobolev PhysicalQuadratic
open ControlFoundations.PhysicalObservations (strong)

/-- The arithmetic condition of Corollary 6.4(i). -/
def Lattice (Z : Set Freq) : Prop :=
  AddSubgroup.closure Z = ⊤ ∧ ∃ k ∈ Z, ∃ l ∈ Z, lenSq k ≠ lenSq l

def mode (k : Freq) (b : Bool) : SmoothField :=
  if b then phases.sine k else phases.cosine k

theorem sol (k : Freq) (b : Bool) : mode k b ∈ solenoidalFields := by
  cases b
  · exact cosine_divergence k
  · exact sine_divergence k

theorem mean_zero (k : Freq) (b : Bool) : PhysicalMean.physicalMean (mode k b) = 0 := by
  cases b
  · exact (zero_mean k).1
  · exact (zero_mean k).2

def profiles (Z : Set Freq) (i : Z × Bool) : C(Registry.Torus,FourierInteraction.Plane) :=
  physical (mode i.1.val i.2)

def seed (Z : Set Freq) (i : Z × Bool) : SmoothField :=
  period⁻¹ • mode i.1.val i.2

theorem seed_sol (Z : Set Freq) (i : Z × Bool) : seed Z i ∈ solenoidalFields :=
  solenoidalFields.smul_mem _ (sol _ _)

theorem seed_mean (Z : Set Freq) (i : Z × Bool) : PhysicalMean.physicalMean (seed Z i) = 0 := by
  change (∫ p in Periodization.cell 1, period⁻¹ • (mode i.1.val i.2).val p) = 0
  rw [integral_smul,show (∫ p in Periodization.cell 1, (mode i.1.val i.2).val p) = 0 from
    mean_zero _ _,smul_zero]

theorem profiles_eq (Z : Set Freq) :
    profiles Z = fun i => PhysicalObservations.representativeField (seed Z i) := rfl

theorem mixed_zero {u v : SmoothField} (h : interaction u v = 0) :
    LinearizedVorticityOperator.mixed u v = 0 := by
  rw [interaction_mixed,smul_eq_zero] at h
  exact h.resolve_left (inv_ne_zero period_pos.ne')

theorem diagonal_zero (m : ℕ) {u : SmoothField} (h : interaction u u = 0) :
    selfConvection m u (smooth _) (periodic _) = 0 := by
  have hz := LinearizedVorticityOperator.realize_mixed u u m
  rw [mixed_zero h,map_zero,projectedMixed_eq_transport_add] at hz
  rw [← two_smul ℝ,eq_comm,smul_eq_zero] at hz
  exact hz.resolve_left two_ne_zero

theorem mixed_rule (m : ℕ) {A : Submodule ℝ (Sobolev (m:ℝ))} (ha : ScalarForcing.MixedClosure A) :
    Modes.Rule interaction (solenoidalFields ⊓ A.comap (realize m)) := by
  intro u v hu hv h
  rw [interaction_mixed]
  refine Submodule.smul_mem _ _ ⟨LinearizedVorticityOperator.mixed_divergence _ _,?_⟩
  change realize m _ ∈ A
  rw [LinearizedVorticityOperator.realize_mixed]
  exact ha u v hu.1 hv.1 (by rw [diagonal_zero m h]; exact A.zero_mem) hu.2 hv.2

theorem generation {Z : Set Freq} (hz : ∀ k ∈ Z, k ≠ 0) (h : Lattice Z)
    (m : ℕ) {A : Submodule ℝ (Sobolev (m:ℝ))}
    (hc : IsClosed (A : Set (Sobolev (m:ℝ)))) (ha : ScalarForcing.MixedClosure A)
    (hs : Modes.hull phases Z ≤ A.comap (realize m)) : strong m ≤ A := by
  apply all_dense m _ hc
  refine (generate (mixed_rule m ha) ?_ hz h.1 h.2).trans inf_le_right
  intro k hk
  exact ⟨⟨cosine_divergence k,hs (Submodule.subset_span ⟨k,hk,Or.inl rfl⟩)⟩,
    ⟨sine_divergence k,hs (Submodule.subset_span ⟨k,hk,Or.inr rfl⟩)⟩⟩

theorem seed_span (Z : Set Freq) (M : Submodule ℝ SmoothField)
    (hs : ∀ i, seed Z i ∈ M) : Modes.hull phases Z ≤ M := by
  apply Submodule.span_le.mpr
  rintro u ⟨k,hk,hu⟩
  have hl (b : Bool) : mode k b ∈ M := by
    have hx := M.smul_mem period (hs (⟨k,hk⟩,b))
    rw [seed,smul_inv_smul₀ period_pos.ne'] at hx
    exact hx
  rcases hu with rfl | rfl
  · exact hl false
  · exact hl true

/-- Corollary 6.4(i) implies (iii), at all integer orders and with the
prescribed background force, including the cases r = 0 and r = 1. -/
theorem controls_of_lattice {Z : Set Freq} [Fintype Z]
    (hz : ∀ k ∈ Z, k ≠ 0) (h : Lattice Z) :
    FiniteControls.Controls (profiles Z) := by
  rw [profiles_eq]
  apply FiniteControls.controls_of_generates _ (seed_sol Z) (seed_mean Z)
  intro m _ A hc ha hs
  exact generation hz h m hc ha (seed_span Z _ hs)

end Planar.FourierControl
