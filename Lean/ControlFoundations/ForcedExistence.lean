module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.EnergyConvergence
public import ControlFoundations.ForceDensity
public import ControlFoundations.SmoothReference
public import ControlFoundations.TerminalGap

/-!
# Existence with the prescribed force and control with a final free interval

Space-time approximation is used here for existence with a specified
force. The controls in the terminal theorem are chosen only after this
existence argument has given the true trace at the switching time.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.ForcedExistence

open Set Filter MeasureTheory FlowAnalysis Registry PhysicalObservations
open RealSmoothSobolev PhysicalPhaseSpace PhysicalForcedReference EnergyApproximation
open CanonicalLinearizedProjection (Family)
open scoped Topology

attribute [local irreducible] TorusSobolev.HasOrder

variable {ν T : ℝ} {x : L2} {f : ℝ → L2} {r : ℕ}

/-- The limiting solution is obtained for the actual unprojected force.
The initial velocities converge independently of the approximating
force sequence. -/
theorem of_sequences (hν : 0 < ν) (hT : 0 < T)
    (hf : MemLp f 2 (volume.restrict (Icc 0 T)))
    (w : ℕ → SmoothField) (hw : ∀ n, w n ∈ solenoidalFields)
    (hx : Tendsto (fun n => physical (w n)) atTop (𝓝 x)) (F : ℕ → Family)
    (hh : Tendsto (fun n => ∫ t in Icc 0 T, ‖physical (field (F n) t) - f t‖ ^ 2)
      atTop (𝓝 0)) :
    ∃ v : ℕ → Reference (ν/period^2) T,
      (∀ n, (v n).state 0 = w n) ∧ (∀ n, (v n).force = F n) ∧
      ∃ u : ℝ → L2, Solution ν T x f u ∧
        TendstoUniformlyOn (fun n => velocity (v n)) u atTop (Icc 0 T) ∧
        Tendsto (fun n => ∫ t in Icc 0 T, hsNorm 1 (velocity (v n) t - u t) ^ 2)
          atTop (𝓝 0) := by
  let D := ConstructedSmoothEvolution.smoothForce (ν/period^2)
    (div_pos hν (sq_pos_of_pos period_pos))
  let v := fun n => D.reference (w n) (hw n) (F n) T
  have hi (n : ℕ) : (v n).state 0 = w n := D.reference_initial _ _ _ _
  refine ⟨v,hi,fun _ => rfl,convergence hν hT v ?_ hf hh
    (fun n => SmoothReference.solution hν hT (v n))⟩
  simpa only [velocity,hi] using hx

/-- No extra restriction on the prescribed force, initial velocity or
time is used for this weak existence theorem. -/
theorem solution (hν : 0 < ν) (hT : 0 < T) (hf : PrescribedForce r T f)
    (hx : Velocity x) : ∃ u : ℝ → L2, Solution ν T x f u := by
  obtain ⟨w,hw,hw'⟩ := initial_sequence hx
  obtain ⟨F,hF⟩ := ForceDensity.sequence hf
  obtain ⟨_,_,_,u,hu,_⟩ := of_sequences hν hT (memLp_data hf.1) w hw hw' F hF
  exact ⟨u,hu⟩

theorem existence : TerminalGap.Existence :=
  fun _ _ hν hT _ _ hf _ hx => solution hν hT hf hx

end ControlFoundations.ForcedExistence
