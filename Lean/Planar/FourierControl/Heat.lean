module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.FourierControl.Shell

/-! # The forced heat equation on a single circle of frequencies -/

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

open FiniteControls (Signals)
open PhysicalControlReachability (rhs)

def response (μ : ℝ) (a : ℝ → ℝ) (t : ℝ) :=
  Real.exp (-(μ*t)) * ∫ s in (0:ℝ)..t, Real.exp (μ*s) * a s

theorem response_deriv (μ : ℝ) {a : ℝ → ℝ} (ha : Continuous a) (t : ℝ) :
    HasDerivAt (response μ a) (a t - μ * response μ a t) t := by
  have hc : Continuous (fun s => Real.exp (μ*s) * a s) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul ha
  have hi := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have hd := (((hasDerivAt_id' t).const_mul μ).neg.exp).mul hi
  convert hd using 1 <;> try rfl
  simp only [response,Pi.neg_apply,mul_one,Real.exp_neg]
  field_simp
  ring

variable {ι : Type} [Fintype ι]

theorem response_drive (g : ι → SmoothField) (μ : ℝ) {T : ℝ} {c : ι → ℝ → ℝ}
    (hc : Signals T c) (m : ℕ) (t : ℝ) :
    HasDerivAt (fun s => realize m (drive g (fun i => response μ (c i)) s))
      (realize m (drive g c t) - μ • realize m (drive g (fun i => response μ (c i)) t)) t := by
  simp only [drive,map_sum,map_smul,Finset.smul_sum,← Finset.sum_sub_distrib,smul_smul,
    ← sub_smul]
  exact HasDerivAt.fun_sum (fun i _ => (response_deriv μ (hc i).1.continuous t).smul_const
    (realize m (g i)))

variable {Z : Set Freq} [Fintype Z] {ν T : ℝ} {r : ℤ} {c : Z × Bool → ℝ → ℝ}

def heat (Z : Set Freq) [Fintype Z] (ν : ℝ) (r : ℤ) (c : Z × Bool → ℝ → ℝ) :=
  drive (seed Z) (fun i => response (ν*eigenvalue r) (c i))

theorem heat_motion (h : ∀ k ∈ Z, lenSq k = r) (hc : Signals T c) :
    Motion ν T (heat Z ν r c) (drive (seed Z) c) := by
  refine ⟨fun t _ => hull_sol Z (drive_mem _ t),?_⟩
  intro m t _
  have hu : heat Z ν r c t ∈ Modes.hull phases Z := drive_mem _ t
  have h0 := diagonal_zero m (Modes.circle_vanishes fourierLaw r h hu hu)
  rw [rhs,h0,sub_zero,eigen_hull m h hu,smul_smul,
    PhysicalPhaseSpace.projection_realize m _ (hull_sol Z (drive_mem c t))]
  exact response_drive _ _ hc m t

theorem heat_initial (ν : ℝ) (r : ℤ) (c : Z × Bool → ℝ → ℝ) :
    heat Z ν r c 0 = 0 := by simp [heat,drive,response]

/-- On a common circle every endpoint from rest lies in the original
finite-dimensional space of controls. -/
theorem shell_obstruction (h : ∀ k ∈ Z, lenSq k = r) :
    closure (TerminalSet (seed Z)) ⊆
      (((Modes.hull phases Z).map (realize 0)) : Set (TorusSobolev.Sobolev ((0:ℕ):ℝ))) := by
  apply closure_minimal _ (hull_closed 0)
  rintro _ ⟨c,hc,w,h0,hw,rfl⟩
  have he := hw.unique (heat_motion h hc) (by positivity) (h0.trans (heat_initial _ _ _).symm)
  rw [he (right_mem_Icc.mpr zero_le_one)]
  exact ⟨_,drive_mem _ _,rfl⟩

end Planar.FourierControl
