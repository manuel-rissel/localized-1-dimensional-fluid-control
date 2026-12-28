module
public import SingleControl.EnergyTorusStable
public import SingleControl.PeriodicNonlinear

/-! # Periodic control under any one of the four saturation assumptions -/

@[expose] public noncomputable section
namespace SingleControl.Energy.Torus
open Set Filter MeasureTheory FlowAnalysis ControlFoundations ControlFoundations.Registry
open RealSmoothSobolev (SmoothField)
open PhysicalPhaseSpace (solenoidalFields)
open PhysicalMean (physicalMean)
open PhysicalObservations (representativeField)
open Planar.TorusCriterion (spanFamily)
open Planar.FiniteControls (energy_data)
open ControlFoundations.SobolevObservations (H forget variations)
open Planar.Periodic (V)
open scoped Topology ContDiff
attribute [local irreducible] TorusSobolev.HasOrder
set_option maxHeartbeats 1200000
variable {ι : Type} [Fintype ι] {g : ι → SmoothField}
  {r m : ℕ} {x : L2} {f : ℝ → L2} {ν T : ℝ} {k : Forcing}

theorem approximation (hm : m ≤ 1) (A : Planar.FixedMean.Data (fun i => representativeField (g i)) ν T f)
    (hg : ∀ i, g i ∈ solenoidalFields) (hz : ∀ i, physicalMean (g i) = 0)
    (hl : Local m (space m k (spanFamily g))) (hx : Velocity x) :
    Planar.Approximation.Periodic.Hypothesis (fun i => representativeField (g i)) (max 1 r) ν T x f :=
  A.hypothesis (available_eq hm A hg hz hl x) hx (le_max_left 1 r)

/-- Linear observations and approximation by the same smooth control. -/
theorem control_linear (hm : m ≤ 1) (hg : ∀ i, g i ∈ solenoidalFields)
    (hz : ∀ i, physicalMean (g i) = 0) (hl : Local m (space m k (spanFamily g))) :
    Planar.FiniteControls.Controls (fun i => representativeField (g i)) := by
  intro ν T ε hν hT hε r l _ f hf hr x hx v hv L
  let A : Planar.FixedMean.Data (fun i => representativeField (g i)) ν T f :=
    ⟨hν,hT,energy_data hf,hr,fun i => Planar.FiniteControls.mean_representative (hz i)⟩
  have hu := approximation (r := r) hm A hg hz hl hx
  exact Planar.Approximation.Periodic.proposition_3_3 hν hT hx hf hr A.zero hu v hv L hε

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
local notation "τ" => volume.restrict (Icc (0:ℝ) T)

/-- The derivative at the target is tested only on the fixed-mean variation space. -/
theorem control_nonlinear (hm : m ≤ 1) (hg : ∀ i, g i ∈ solenoidalFields)
    (hz : ∀ i, physicalMean (g i) = 0) (hl : Local m (space m k (spanFamily g)))
    (hν : 0 < ν) (hT : 0 < T) (hx : Velocity x)
    (hf : MemL2Hs (max 1 r - 1) T f) (hr : ∀ᵐ t ∂τ, IsReal (f t))
    (v : V r) (hv : mean (forget r v.val) = mean x + ∫ t in (0:ℝ)..T, mean (f t))
    (F : H r → E) (D : variations r →L[ℝ] E)
    (hc : ∀ᶠ w in 𝓝 (0 : variations r), ContinuousAt (fun z : variations r => F (v.val+z.val)) w)
    (hd : HasFDerivAt (fun z : variations r => F (v.val+z.val)) D 0)
    (hs : Function.Surjective D) {ε : ℝ} (hε : 0 < ε) :
    ∃ α : ι → ℝ → ℝ, Planar.FiniteControls.Signals T α ∧
      ∃ u : ℝ → L2, Solution ν T x (Planar.FiniteControls.total f
        (fun i => representativeField (g i)) α) u ∧
        ∃ y : V r, forget r y.val = u T ∧ hsNorm r (u T - forget r v.val) < ε ∧
          F y.val = F v.val := by
  let A : Planar.FixedMean.Data (fun i => representativeField (g i)) ν T f :=
    ⟨hν,hT,energy_data hf,hr,fun i => Planar.FiniteControls.mean_representative (hz i)⟩
  have hu := approximation (r := r) hm A hg hz hl hx
  exact SingleControl.Periodic.proposition_3_3_nonlinear hν hT hx hf hr A.zero hu v hv F D hc hd hs hε


end SingleControl.Energy.Torus
