module
public import SingleControl.Theorems.FourierFamily
public import Planar.FourierControlCriterion

/-! # A nondegenerate physical observation from rest

Each nonzero mean-free smooth target gives an admissible scalar C¹
observation by pairing with that same target. This tests the nonlinear
control conclusion without requiring exact matching for a rank-zero map.
-/

@[expose] public noncomputable section
namespace SingleControl.Theorems
open Set Filter MeasureTheory FlowAnalysis ControlFoundations Planar.Fourier Planar.FourierControl
open RealSmoothSobolev (SmoothField realize smooth periodic)
open Planar.FourierInteraction
open ControlFoundations.Registry (period period_pos)
open FourierLeray (Frequency Coefficient)
open TorusFourier (fourier TorusL2)
open PhysicalPhaseSpace (solenoidalFields)
open PhysicalMean (physicalMean)
open PhysicalObservations (representativeField)
open scoped Topology ContDiff ComplexConjugate
attribute [local irreducible] TorusSobolev.HasOrder

open ControlFoundations.Registry (L2 Velocity Solution mean pairing hsNorm)
open ControlFoundations.SobolevObservations (forget)
open Planar.FiniteControls (Signals)
open Planar.Periodic (V smoothVelocity smooth_underlying)
open Planar.FourierControl (TerminalSet from_rest)
open ControlFoundations.PhysicalObservations (realization realization_realize toL2_representativeField)

local notation "phys" => ControlFoundations.PhysicalObservations.physical
variable {ι : Type} [Fintype ι] {g : ι → SmoothField} {v : SmoothField}

theorem physical_ne_zero (hn : v ≠ 0) : phys v ≠ 0 := by
  rw [← realization_realize 0]
  exact (map_ne_zero_iff _ (TerminalSmoothing.realization_injective 0)).mpr
    ((map_ne_zero_iff _ (RealSmoothSobolev.realize_injective 0)).mpr hn)

theorem positive_pairing (hn : v ≠ 0) : 0 < pairing (phys v) (phys v) := by
  have he : pairing (phys v) (phys v) = ‖phys v‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) (phys v)
  rw [he]
  exact sq_pos_of_pos (norm_pos_iff.mpr (physical_ne_zero hn))

/-- The scalar observation z ↦ (z,v) on the physical velocity space. -/
def observeMode (v : SmoothField) : V 0 →L[ℝ] (Fin 1 → ℝ) :=
  ContinuousLinearMap.pi fun _ =>
    (Momentum.observation (phys v)).comp ((forget 0).comp (V 0).subtypeL)

theorem observeMode_apply (v : SmoothField) (z : V 0) (i : Fin 1) :
    observeMode v z i = pairing (forget 0 z.val) (phys v) :=
  Momentum.observation_apply _ _

theorem observation_onto (hv : v ∈ solenoidalFields) (hz : physicalMean v = 0) (hn : v ≠ 0)
    (y : Fin 1 → ℝ) :
    ∃ w : V 0, mean (forget 0 w.val) = 0 ∧
      fderiv ℝ (observeMode v) (smoothVelocity 0 v hv) w = y := by
  let a := y 0 / pairing (phys v) (phys v)
  refine ⟨a • smoothVelocity 0 v hv,?_,?_⟩
  · have hm := Planar.FiniteControls.mean_representative hz
    rw [toL2_representativeField] at hm
    rw [Submodule.coe_smul_of_tower,map_smul,smooth_underlying,
      ← ForcedMean.meanCLM_apply,map_smul,ForcedMean.meanCLM_apply,hm,smul_zero]
  · rw [ContinuousLinearMap.fderiv,map_smul]
    funext i
    fin_cases i
    rw [Pi.smul_apply,observeMode_apply,smooth_underlying,smul_eq_mul]
    exact div_mul_cancel₀ _ (positive_pairing hn).ne'

/-- The smooth representative of a physical weak solution both approximates
the target and attains its strictly positive pairing. -/
theorem FamilyControls.observe_from_rest (h : FamilyControls (fun i => representativeField (g i)))
    (hv : v ∈ solenoidalFields) (hz : physicalMean v = 0) (hn : v ≠ 0)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ c : ι → ℝ → ℝ, Signals 1 c ∧ ∃ w : ℝ → SmoothField,
      w 0 = 0 ∧ Motion (1/period^2) 1 w (drive g c) ∧
      ‖realize 0 (w 1) - realize 0 v‖ < ε ∧
      pairing (phys (w 1)) (phys v) = pairing (phys v) (phys v) := by
  have hm : mean (forget 0 (smoothVelocity 0 v hv).val) =
      mean 0 + ∫ t in (0:ℝ)..1, mean ((0 : ℝ → L2) t) := by
    have hz' := Planar.FiniteControls.mean_representative hz
    rw [toL2_representativeField] at hz'
    rw [smooth_underlying,hz']
    simp only [Pi.zero_apply,← ForcedMean.meanCLM_apply,map_zero,intervalIntegral.integral_zero,
      add_zero]
  obtain ⟨c,hc,u,hu,y,hy,_,hd,he⟩ :=
    h 1 1 (period^2 * ε) one_pos one_pos (mul_pos (sq_pos_of_pos period_pos) hε)
      0 1 le_rfl 0 (rest_data 1) (Eventually.of_forall (fun _ => rest_velocity.1))
      0 rest_velocity (smoothVelocity 0 v hv) hm univ univ_mem (observeMode v)
      (observeMode v).contDiff.contDiffOn (observation_onto hv hz hn)
  obtain ⟨w,h0,hw,heq⟩ := from_rest g hc hu
  refine ⟨c,hc,w,h0,hw,?_,?_⟩
  · rw [heq,smooth_underlying,EnergyApproximation.hs_physical] at hd
    exact (mul_lt_mul_iff_right₀ (sq_pos_of_pos period_pos)).mp hd
  · have eq := congrFun he 0
    rw [observeMode_apply,observeMode_apply,hy,heq,smooth_underlying] at eq
    exact eq

theorem FamilyControls.terminal_closure (h : FamilyControls (fun i => representativeField (g i)))
    (hv : v ∈ solenoidalFields) (hz : physicalMean v = 0) (hn : v ≠ 0) :
    realize 0 v ∈ closure (TerminalSet g) := by
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨c,hc,w,h0,hw,hd,_⟩ := h.observe_from_rest hv hz hn ε hε
  exact ⟨_,⟨c,hc,w,h0,hw,rfl⟩,by rwa [dist_comm,dist_eq_norm]⟩

end SingleControl.Theorems
