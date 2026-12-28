module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.ActuatorPair
public import ControlFoundations.ForcedRegion
public import ControlFoundations.ForcedQuadratic
public import ControlFoundations.ForcedTransport
public import ControlFoundations.ForcedPulse
public import ControlFoundations.ForcedFreeComparison
public import ControlFoundations.AdjointPropagation
public import ControlFoundations.AdjointEvolution
public import ControlFoundations.ForcedTerminal
public import FlowAnalysis.PhysicalAvailabilityInvariants

/-! # Availability rules for the forced Navier--Stokes evolution -/

@[expose] public section
noncomputable section
namespace ControlFoundations.FullControl

open Set MeasureTheory FlowAnalysis RealSmoothSobolev TorusSobolev PhysicalPhaseSpace
open PhysicalActuatorCoefficients PhysicalObservations ForcedEvolution ForcedSpace
open Registry Families

attribute [local irreducible] TorusSobolev.HasOrder

variable {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    {ν T : ℝ} {m : ℕ} {f : ℝ → L2}

theorem rules (e : Evolution C(K,phase m)) (hν : 0 < ν) (hm : 1 ≤ m)
    (D : SmoothFreeEvolution.Data ν) (Q : ℝ → ℝ) (H : Model e hν D Q) :
    ForcedGeometry.Rules (ambient e H.idle) := by
  refine ⟨isClosed_ambient _ _,?_,fun Y W hY hstat _ =>
    AdjointEvolution.transport_mem e hν hm D Q H Y W hY
      (by rw [hstat m]; exact (ambient e H.idle).zero_mem)⟩
  intro u v hu hv hsu hsv ha hb
  let d : strong m := ⟨realize m u,realize_mem_smoothStates m u hu,momentum_zero ha⟩
  let d' : strong m := ⟨realize m v,realize_mem_smoothStates m v hv,momentum_zero hb⟩
  let w := LinearizedVorticityOperator.mixed u v
  have hw : realize m w ∈ strong m := (mem_strong_iff _ _).mpr
    ⟨w,LinearizedVorticityOperator.mixed_divergence u v,
      LinearizedVorticityOperator.mixed_mean_zero u v hu hv,rfl⟩
  rw [← LinearizedVorticityOperator.realize_mixed]
  apply (mem_ambient_iff _ H.idle ⟨_,hw⟩).mpr
  exact available_mixed hν hm H u v hu hv hsu hsv (d := d) (f := d') rfl rfl
    (LinearizedVorticityOperator.realize_mixed u v m)
    ((mem_ambient_iff _ H.idle d).mp ha) ((mem_ambient_iff _ H.idle d').mp hb)

omit [T2Space K] in
theorem model (K : Type*) [TopologicalSpace K] [CompactSpace K]
    (hm : 1 ≤ m) (hν : 0 < ν) (hT : 0 < T) (hf : ∃ F, ForceCost.Approx m T f F)
    (he : ForcedReach.FreeEndpoint m ν T f) (g : Fin 2 → SmoothField)
    (hg : ∀ i, g i ∈ solenoidalFields) (D : SmoothFreeEvolution.Data (ν/period^2)) :
    Model (ForcedReach.evolution K (fun i => representativeField (g i)) m ν T f he)
      (div_pos hν (sq_pos_of_pos period_pos)) D
      (ForceCost.Q m f (ForcedStability.forceCost m (ν/period^2))) := by
  have hν' := div_pos hν (sq_pos_of_pos period_pos)
  obtain ⟨F,hF⟩ := hf
  have hfm := hF.data
  refine ⟨ForcedPulse.idle hm hν ⟨F,hF⟩ he g hg,
    ForceCost.Q_mono hfm (ForcedStability.forceCost_nonneg m hν'),
    ForceCost.Q_continuous hfm hT.le _,?_,
    ForcedFreeComparison.comparison_of_approximation m hm hν hF K _ he D⟩
  intro x
  exact closure_minimal (s := (smoothStates m : Set (Sobolev (m:ℝ))))
    (fun _ hu => PhysicalAvailabilityInvariants.isReal_of_mem_smoothStates m hu)
    (PhysicalAvailabilityInvariants.isClosed_real_sobolev m) x.property

end ControlFoundations.FullControl
