module
public import SingleControl.MeshEnergyBounds
public import SingleControl.MeshEnergyAdvection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! # The homogeneous transport law with a signed pulse -/
@[expose] public noncomputable section
namespace SingleControl.Mesh.Energy
open Set Filter Topology MeasureTheory
open LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse SingleControl.Pulse.Cartesian SingleControl.Pulse.Cartesian.SlotEnergy
open scoped InnerProductSpace ContDiff
set_option maxHeartbeats 800000

open SingleControl.Cone.Rough (time shift_ae)
open SingleControl.Calibration (signedDrift)
variable {E Γ : Set Plane} {s : Pulse.Slot} {g v T A B C R X : ℝ}
  {dom : Domain (interior E) Γ} {z ψ z₁ : Scalar (interior E)} {V H₀ D₀ D₁ : H (interior E)}
  {a b c : ℝ → ℝ} {W Q Z : ℝ → Scalar (interior E)} {P G L F : ℝ → H (interior E)}
variable {u : Flow}

variable (d : Data dom s g T A B C X V a b c z z₁ D₀ D₁ W Q Z P G L F u)
include d

theorem Data.law (hp : WeakPoisson z ψ H₀) (hr : SlotEnergy.factor dom A B ≤ R) :
    ∀ᵐ r ∂time (span s g), let t := shift s g r;
      DirichletGraph (lifted s Q W a z t) (homGrad s L G a D₀ t) ∧
      TransportLaw (lifted s Q W a z t) (homGrad s L G a D₀ t)
        (net s Q V F G P L a b H₀ t)
        (bodyLift F a D₀ t) (inserted dom s.stop s.r Q Z (fun r => a r • V) t)
        (toll dom z V A B C (b t) (deriv a t)) R := by
  have hi : ∀ᵐ r ∂time (span s g), shift s g r ∈ Ioo (origin s g) s.stop := by
    apply (shift_measure s g).quasiMeasurePreserving.ae
    rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
    exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [hi,local_graph d.localMotion d.wall d.homogeneous,d.localMotion.flux,
    (shift_measure s g).quasiMeasurePreserving.ae (ae_restrict_of_ae d.products.2)]
    with r ht hg hflux hv
  have h := signed_transport d.wind d.stream hflux hv (d.agrees ht)
  have hi' := Icc_subset_Icc d.start d.finish (Ioo_subset_Icc_self ht)
  refine ⟨hg,?_⟩
  exact drift_cost d.wind d.lift hg hp (d.amplitude _ hi') (d.kinetic _) hr h
    (F (shift s g r)) (deriv a (shift s g r))

end SingleControl.Mesh.Energy
