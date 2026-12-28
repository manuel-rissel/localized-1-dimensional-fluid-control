module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.FourierControl.Criterion

/-! # Euler returns and local saturation on the flat torus -/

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

open LocalTorusForcing (toTorus)
open PhysicalMean (physicalMean quotient)
open CoreTransportSobolev (projectedMixed)
open PhysicalQuadratic (selfConvection)
open LinearizedVorticityOperator (mixed_divergence mixed_mean_zero realize_mixed)
open ControlFoundations.PhysicalObservations (strong mem_strong_iff)

abbrev H1 := TorusSobolev.Sobolev ((1 : ℕ):ℝ)

/-- Unit-cell version of the projected quadratic term. Under rescaling
of space and velocity by the period this is conjugate to the original
convection operator. -/
def B (u : SmoothField) : SmoothField :=
  (2:ℝ)⁻¹ • LinearizedVorticityOperator.mixed u u

theorem realize_B (m : ℕ) (u : SmoothField) :
    realize m (B u) = selfConvection m u (smooth _) (periodic _) := by
  rw [B,map_smul,realize_mixed,PhysicalQuadratic.projectedMixed_eq_transport_add,← two_smul ℝ,
    inv_smul_smul₀ two_ne_zero]
  rfl

theorem B_sol (u : SmoothField) : B u ∈ solenoidalFields :=
  solenoidalFields.smul_mem _ (mixed_divergence _ _)

theorem B_mean {u : SmoothField} (hu : u ∈ solenoidalFields) : physicalMean (B u) = 0 := by
  change (∫ p in Periodization.cell 1, (2:ℝ)⁻¹ • (LinearizedVorticityOperator.mixed u u).val p) = 0
  rw [integral_smul]
  exact (congrArg ((2:ℝ)⁻¹ • ·) (mixed_mean_zero u u hu hu)).trans (smul_zero _)

/-- Linearized Euler equation along a prescribed smooth trajectory.
The equation is imposed in every integral Sobolev norm. -/
structure Linearized (Y : ℝ → SmoothField) (s S : ℝ) (W : ℝ → SmoothField) : Prop where
  sol : ∀ t ∈ Icc s S, W t ∈ solenoidalFields
  deriv : ∀ m t, t ∈ Icc s S → HasDerivAt (fun a => realize m (W a))
    (-projectedMixed m (Y t) (W t) (smooth _) (smooth _) (periodic _) (periodic _)) t

def smoothPairs (Y : ℝ → SmoothField) (s S : ℝ) : Set (H1 × H1) :=
  {q | ∃ W, Linearized Y s S W ∧ physicalMean (W s) = 0 ∧ physicalMean (W S) = 0 ∧
    q = (realize 1 (W s),realize 1 (W S))}

/-- The graph of the extension from smooth zero-mean data, closed in
the two H¹ norms. In particular the return property below is tested on
nonsmooth inputs as well. -/
def propagates (Y : ℝ → SmoothField) (s S : ℝ) (x y : H1) : Prop :=
  (x,y) ∈ closure (smoothPairs Y s S)

/-- Definition 4.1(a). Only the two endpoints and the time-independent
right-hand side must lie in the subspace. -/
def Returns (A : Submodule ℝ H1) : Prop :=
  ∀ S : ℝ, 0 < S → ∀ (D : SmoothField) (Y : ℝ → SmoothField),
  D ∈ solenoidalFields → physicalMean D = 0 →
  Motion 0 S Y (fun _ => D) → (∀ t ∈ Icc (0:ℝ) S, physicalMean (Y t) = 0) →
  realize 1 (Y 0) ∈ A → realize 1 (Y S) ∈ A → realize 1 D ∈ A →
  ∀ s ∈ Icc (0:ℝ) S, ∀ x y, propagates Y s S x y → x ∈ A → y ∈ A

def admissible (H : Submodule ℝ SmoothField) (A : Submodule ℝ H1) : Prop :=
  H ≤ A.comap (realize 1) ∧ IsClosed (A : Set H1) ∧ Returns A

def generated (H : Submodule ℝ SmoothField) : Submodule ℝ H1 :=
  sInf {A | admissible H A}

theorem generated_admissible (H : Submodule ℝ SmoothField) : admissible H (generated H) := by
  refine ⟨?_,?_,?_⟩
  · intro x hx
    exact Submodule.mem_sInf.mpr fun A (ha : admissible H A) => ha.1 hx
  · rw [generated,Submodule.coe_sInf]
    exact isClosed_biInter fun A (ha : admissible H A) => ha.2.1
  · intro S hS D Y hd hd0 hy hy0 h0 he hf s hs x y hp hx
    refine Submodule.mem_sInf.mpr fun A (ha : admissible H A) => ?_
    have hle : generated H ≤ A := sInf_le (s := {A | admissible H A}) ha
    exact ha.2.2 S hS D Y hd hd0 hy hy0 (hle h0) (hle he) (hle hf) s hs x y hp (hle hx)

def disk (p : Plane) (r : ℝ) : Set Plane :=
  {q | (q.1-p.1)^2 + (q.2-p.2)^2 < r^2}

/-- Definition 4.1(b) with a flat, injectively embedded disk on the unit torus. -/
def LocallySaturating (H : Submodule ℝ SmoothField) : Prop :=
  ∃ p : Plane, ∃ r : ℝ, 0 < r ∧ 2*r < 1 ∧
    ∀ u : SmoothField, u ∈ solenoidalFields →
      tsupport (quotient u (smooth _) (periodic _)) ⊆ toTorus '' disk p r →
      realize 1 (B u) ∈ generated H

theorem local_of_strong {H : Submodule ℝ SmoothField} (h : strong 1 ≤ generated H) :
    LocallySaturating H := by
  refine ⟨0,1/4,by norm_num,by norm_num,?_⟩
  intro u hu _
  exact h ((mem_strong_iff _ _).mpr ⟨B u,B_sol u,B_mean hu,rfl⟩)

end Planar.FourierControl
