module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.FourierControl.Rest

/-! # The subgroup obstruction for arbitrary weak solutions from rest -/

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

open PhysicalTranslation (translate operator operator_realize)

variable {Z : Set Freq}

theorem period_drive [Fintype Z] {p : Plane} (hp : IsPeriod Z p)
    (c : Z × Bool → ℝ → ℝ) (t : ℝ) :
    translate p (drive (seed Z) c t) = drive (seed Z) c t := by
  rw [drive,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [seed,map_smul,map_smul,shift_mode (hp i.1 i.1.property)]

theorem period_obstruction [Fintype Z] {p : Plane} (hp : IsPeriod Z p)
    {x : TorusSobolev.Sobolev ((0:ℕ):ℝ)} (hx : x ∈ closure (TerminalSet (seed Z))) :
    operator 0 p x = x := by
  apply closure_minimal (t := {x | operator 0 p x = x}) _
    (isClosed_eq (operator 0 p).continuous continuous_id) hx
  rintro _ ⟨c,_,w,h0,hw,rfl⟩
  change operator 0 p (realize 0 (w 1)) = _
  rw [operator_realize,hw.symmetric (by positivity) p (by rw [h0,map_zero])
    (fun t _ => period_drive hp c t) 1 (right_mem_Icc.mpr zero_le_one)]

/-- A proper subgroup leaves an observable translation symmetry even
in the energy closure of all terminal velocities from rest. -/
theorem full_subgroup [Fintype Z] (h : FiniteControls.Controls (profiles Z)) :
    AddSubgroup.closure Z = ⊤ := by
  by_contra hn
  obtain ⟨p,hp,k,hk,hm⟩ := proper_period hn
  rw [profiles_eq] at h
  have hc := terminal_closure h (v := phases.cosine k) (cosine_divergence k) (zero_mean k).1
  have hi := period_obstruction hp hc
  rw [operator_realize] at hi
  exact shift_moves hk hm (RealSmoothSobolev.realize_injective 0 hi)

end Planar.FourierControl
