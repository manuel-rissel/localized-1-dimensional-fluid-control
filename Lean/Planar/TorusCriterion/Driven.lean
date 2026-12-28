module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.FourierControl.Euler
public import ScalarForcing.CoastExistence
public import ScalarForcing.ArcDynamics

/-! # Euler arcs with constant forcing, restriction and reversal -/

@[expose] public noncomputable section
namespace Planar.TorusCriterion
open Set Filter MeasureTheory FlowAnalysis ControlFoundations Planar.FourierControl
open RealSmoothSobolev (SmoothField realize smooth periodic)
open PhysicalPhaseSpace (solenoidalFields)
open PhysicalMean (physicalMean)
open TorusSobolev (Sobolev)
open ControlFoundations.PhysicalObservations (strong mem_strong_iff)
open scoped Topology ContDiff
attribute [local irreducible] TorusSobolev.HasOrder
set_option maxHeartbeats 1500000

open ScalarForcing.Coast
open PhysicalControlReachability (rhs)
open PhysicalQuadratic (selfConvection selfConvection_smul)

/-- The forced Euler equation with a time-independent smooth force. -/
structure Driven (F : SmoothField) (τ : ℝ) (Y : ℝ → SmoothField) : Prop where
  force : F ∈ solenoidalFields
  sol : ∀ t ∈ Icc (0:ℝ) τ, Y t ∈ solenoidalFields
  deriv : ∀ n : ℕ, ∀ t ∈ Icc (0:ℝ) τ, HasDerivAt (fun s => realize n (Y s))
    (realize n F - selfConvection n (Y t) (smooth _) (periodic _)) t

variable {F : SmoothField} {τ s : ℝ} {Y : ℝ → SmoothField}

theorem driven (hf : F ∈ solenoidalFields) (hy : Motion 0 τ Y (fun _ => F)) :
    Driven F τ Y := by
  refine ⟨hf,hy.sol,?_⟩
  intro m t ht
  have hd := hy.deriv m t ht
  rwa [rhs,PhysicalPhaseSpace.projection_realize m _ hf,zero_smul,sub_zero] at hd

theorem Driven.background (hy : Driven F τ Y) : Background τ Y :=
  ⟨hy.sol,fun n t ht => (hy.deriv n t ht).continuousAt.continuousWithinAt⟩

private theorem reflected {t : ℝ} (ht : t ∈ Icc (0:ℝ) τ) : τ-t ∈ Icc (0:ℝ) τ :=
  ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩

theorem Driven.reverse (hY : Driven F τ Y) : Driven F τ (fun t => -Y (τ-t)) := by
  refine ⟨hY.force,fun _ ht => solenoidalFields.neg_mem (hY.sol _ (reflected ht)),?_⟩
  intro n t ht
  have hd := (hY.deriv n _ (reflected ht)).scomp t ((hasDerivAt_id' t).const_sub τ)
  have he : selfConvection n ((-1 : ℝ) • Y (τ-t) : SmoothField) (smooth _) (periodic _) =
      (-1 : ℝ)^2 • selfConvection n (Y (τ-t)) (smooth _) (periodic _) :=
    selfConvection_smul n _ (smooth _) (periodic _) _
  rw [show (-1 : ℝ) • Y (τ-t) = -Y (τ-t) from neg_one_smul ℝ (Y (τ-t)),neg_sq,one_pow,one_smul] at he
  rw [neg_one_smul] at hd
  simp only [he,map_neg]
  have hd' := hd.neg
  rw [neg_neg] at hd'
  exact hd'

theorem Driven.initial (hY : Driven F τ Y) (hs : s ≤ τ) : Driven F s Y :=
  ⟨hY.force,fun _ ht => hY.sol _ ⟨ht.1,ht.2.trans hs⟩,
   fun n _ ht => hY.deriv n _ ⟨ht.1,ht.2.trans hs⟩⟩

private theorem shifted (hs : 0 ≤ s) {t : ℝ} (ht : t ∈ Icc (0:ℝ) (τ-s)) :
    s+t ∈ Icc (0:ℝ) τ := ⟨add_nonneg hs ht.1,by linarith [ht.2]⟩

theorem Driven.tail (hY : Driven F τ Y) (hs : 0 ≤ s) :
    Driven F (τ-s) (fun t => Y (s+t)) := by
  refine ⟨hY.force,fun _ ht => hY.sol _ (shifted hs ht),?_⟩
  intro n t ht
  have hd := (hY.deriv n _ (shifted hs ht)).scomp t ((hasDerivAt_id' t).const_add s)
  rw [one_smul] at hd
  exact hd

end Planar.TorusCriterion
