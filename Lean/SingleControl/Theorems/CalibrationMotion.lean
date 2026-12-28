module
public import SingleControl.SignedRealizationCompact
public import SingleControl.Theorems.CalibrationScalars
import Mathlib.Tactic.Positivity

/-! # The spatial field and coefficients of a physical round -/

@[expose] public noncomputable section
namespace SingleControl.Calibration
open Set Filter Topology MeasureTheory Real LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse.Cartesian SingleControl.Cone.Rough
open Planar.ArcControl SingleControl.Pulse
open scoped ENNReal InnerProductSpace ContDiff

open SingleControl.Cone.Passive
open Planar.WallData (read read_ae)
variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p : Densities c} {Y : H Ω}
  {I : SignedRealization.Law p} {F : Finset (SignedRealization.Probe I)}


theorem angleCost_explicit (a b α A₀ θ : ℝ) {b₀ : ℝ → ℝ} (hb : Preparation b₀) :
    angleCost a b α A₀ b₀ θ =
      (b-a)*A₀*((1+α)*θ + θ^6*(∫ t in (0:ℝ)..1, b₀ t)) :=
  refundCoefficient_eq a b α A₀ θ hb

theorem meanShift_explicit (A₀ θ : ℝ) {b₀ : ℝ → ℝ} (hb : Preparation b₀) :
    meanShift A₀ b₀ θ = -A₀*θ^6*(∫ t in (0:ℝ)..1, b₀ t) :=
  passiveCoefficient_eq A₀ θ hb

theorem unit_motion (dom : Domain Ω Γ) (m : Cut.OutwardLift p Y)
    (α : ℝ) (b₀ : ↥F → ℝ) :
    ∃ X₀ : H Ω, (∃ C ≥ 0, ∀ᵐ t ∂volume.restrict Ω, ‖X₀ t‖ ≤ C) ∧
      ∀ θ A₀ : ℝ, ∀ᵐ t ∂volume.restrict Ω,
        vector (SignedRealization.drift dom m α b₀ θ A₀ t) = (A₀*θ) • X₀ t := by
  have hc : Continuous (fun t => vector (SignedRealization.drift dom m α b₀ 1 1 t)) :=
    vectorEquiv.continuous.comp (SignedRealization.drift_smooth dom m α b₀ 1 1).continuous
  let X₀ := read dom hc
  obtain ⟨C,hC⟩ := dom.bounded.isCompact_closure.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨X₀,⟨max C 0,le_max_right _ _,?_⟩,?_⟩
  · filter_upwards [read_ae dom hc,ae_restrict_mem dom.isOpen.measurableSet] with t ht hi
    exact (congrArg (‖·‖) ht).trans_le ((hC t (subset_closure hi)).trans (le_max_left _ _))
  intro θ A₀
  filter_upwards [read_ae dom hc] with t ht
  change _ = (A₀*θ) • read dom hc t
  rw [ht,SignedRealization.drift,SignedRealization.drift,one_smul,one_smul,← mul_smul]
  exact map_smul vectorEquiv (A₀*θ) _

variable {A : Set Plane} {L : ℝ} {f : Frame L}
  {c : Arcs (interior A) Γ} {p : Densities c} {ψ : ℝ → ℝ}

theorem setup_multiplier (g : Setup f c p ψ) (v : Scalar (interior A)) :
    ∀ᵐ x ∂volume.restrict (interior A), g.M v x = v x • g.Y₀ x := by
  filter_upwards [g.field.acts v,g.represents] with x he ht
  rw [he,ht]

end SingleControl.Calibration
