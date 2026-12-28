module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.FourierControl.Periods

/-! # Every controlled endpoint from rest has a smooth representative -/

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

open CanonicalLinearizedProjection (Family)
open ControlFoundations.Registry (L2 Velocity MemL2Hs Solution IsReal haar toL2 mean)
open PhysicalObservations (representativeField realization realization_realize toL2_representativeField)
open PhysicalForcedReference (field)
open FiniteControls (Signals total)

variable {ι : Type} [Fintype ι] {T : ℝ} {c : ι → ℝ → ℝ}

def drive (g : ι → SmoothField) (c : ι → ℝ → ℝ) (t : ℝ) : SmoothField :=
  ∑ i, c i t • g i

theorem drive_apply (g : ι → SmoothField) (t : ℝ) (p : Plane) :
    (drive g c t).val p = ∑ i, c i t • (g i).val p :=
  map_sum ((LinearMap.proj p).comp RealSmoothSobolev.smoothFields.subtype)
    (fun i => c i t • g i) Finset.univ

def family (g : ι → SmoothField) (hc : Signals T c) : Family where
  value t := (drive g c t).val
  smooth := by
    change ContDiff ℝ ∞ (fun z : ℝ × Plane => (drive g c z.1).val z.2)
    simp only [drive_apply]
    exact ContDiff.sum (fun i _ =>
      ((hc i).1.comp contDiff_fst).smul ((smooth (g i)).comp contDiff_snd))
  periodic t := periodic _

theorem drive_physical (g : ι → SmoothField) (c : ι → ℝ → ℝ) (t : ℝ) :
    PhysicalObservations.physical (drive g c t) =
      total 0 (fun i => representativeField (g i)) c t := by
  rw [← realization_realize 0,drive,map_sum,map_sum]
  simp only [map_smul,realization_realize,total,Pi.zero_apply,zero_add,toL2_representativeField]

theorem zero_physical : PhysicalObservations.physical 0 = 0 := by
  rw [← realization_realize 0,map_zero,map_zero]

theorem rest_velocity : Velocity 0 := by
  rw [← zero_physical]
  exact Periodic.physical_velocity solenoidalFields.zero_mem

theorem rest_data (T : ℝ) : MemL2Hs 0 T 0 := by
  refine ⟨aestronglyMeasurable_zero, Eventually.of_forall (fun _ => SobolevNorm.memHs_zero _), ?_⟩
  simp only [SobolevNorm.hsNorm_zero,Registry.ordinaryL2Norm,Pi.zero_apply,norm_zero,mul_zero]
  simp

/-- From rest with a smooth finite drive, every weak solution has the terminal
value of a smooth reference. The argument uses energy-class uniqueness. -/
theorem from_rest (g : ι → SmoothField) (hc : Signals 1 c) {u : ℝ → L2}
    (hu : Solution 1 1 0 (total 0 (fun i => representativeField (g i)) c) u) :
    ∃ w : ℝ → SmoothField, w 0 = 0 ∧ Motion (1/period^2) 1 w (drive g c) ∧
      u 1 = PhysicalObservations.physical (w 1) := by
  let D := ConstructedSmoothEvolution.smoothForce (1/period^2)
    (div_pos one_pos (sq_pos_of_pos period_pos))
  let v := D.reference 0 solenoidalFields.zero_mem (family g hc) 1
  have hi : v.state 0 = 0 := D.reference_initial _ _ _ _
  have he : field v.force = drive g c := rfl
  refine ⟨v.state,hi,⟨v.divergence,?_⟩,?_⟩
  · intro m t ht
    rw [← he]
    exact v.hasDerivAt m t ht
  have hv := SmoothReference.solution one_pos one_pos v
  rw [hi,zero_physical,he,show (fun t => PhysicalObservations.physical (drive g c t)) =
    total 0 (fun i => representativeField (g i)) c from funext (drive_physical _ _)] at hv
  obtain ⟨hf,hr⟩ := FiniteControls.energy_total (rest_data 1)
    (Eventually.of_forall (fun _ => rest_velocity.1)) (fun i => representativeField (g i)) hc
  exact Periodic.order_one_unique one_pos one_pos hf hr hu hv (right_mem_Icc.mpr zero_le_one)

def TerminalSet (g : ι → SmoothField) : Set (TorusSobolev.Sobolev ((0:ℕ):ℝ)) :=
  {x | ∃ c : ι → ℝ → ℝ, Signals 1 c ∧ ∃ w : ℝ → SmoothField,
    w 0 = 0 ∧ Motion (1/period^2) 1 w (drive g c) ∧ x = realize 0 (w 1)}

theorem terminal_closure {g : ι → SmoothField}
    (h : FiniteControls.Controls (fun i => representativeField (g i)))
    {v : SmoothField} (hv : v ∈ solenoidalFields) (hz : PhysicalMean.physicalMean v = 0) :
    realize 0 v ∈ closure (TerminalSet g) := by
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  have hm : mean (ControlFoundations.SobolevObservations.forget 0 (Periodic.smoothVelocity 0 v hv).val) =
      mean 0 + ∫ t in (0:ℝ)..1, mean ((0 : ℝ → L2) t) := by
    have hz' := FiniteControls.mean_representative hz
    rw [toL2_representativeField] at hz'
    rw [Periodic.smooth_underlying,hz']
    simp only [Pi.zero_apply,← ForcedMean.meanCLM_apply,map_zero,intervalIntegral.integral_zero,
      add_zero]
  obtain ⟨c,hc,u,hu,y,hy,hd,_⟩ := h 1 1 (period^2 * ε) one_pos one_pos
    (mul_pos (sq_pos_of_pos period_pos) hε) 0 1 le_rfl 0 (rest_data 1)
    (Eventually.of_forall (fun _ => rest_velocity.1)) 0 rest_velocity
    (Periodic.smoothVelocity 0 v hv) hm 0
  obtain ⟨w,h0,hw,he⟩ := from_rest g hc hu
  refine ⟨_,⟨c,hc,w,h0,hw,rfl⟩,?_⟩
  rw [he,Periodic.smooth_underlying,EnergyApproximation.hs_physical] at hd
  rw [dist_comm,dist_eq_norm]
  exact (mul_lt_mul_iff_right₀ (sq_pos_of_pos period_pos)).mp hd

end Planar.FourierControl
