module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.FourierControl.Graph

/-! # On a single circle Euler returns generate no additional directions -/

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

open PhysicalControlReachability (rhs)

variable {Z : Set Freq} {r : ℤ}

theorem affine_shell (h : ∀ k ∈ Z, lenSq k = r) {u D : SmoothField}
    (hu : u ∈ Modes.hull phases Z) (hD : D ∈ Modes.hull phases Z) (T : ℝ) :
    Motion 0 T (fun t => u + t • D) (fun _ => D) := by
  have hm (t : ℝ) := (Modes.hull phases Z).add_mem hu ((Modes.hull phases Z).smul_mem t hD)
  refine ⟨fun t _ => hull_sol Z (hm t),?_⟩
  intro m t _
  have hb := diagonal_zero m (Modes.circle_vanishes fourierLaw r h (hm t) (hm t))
  rw [rhs,zero_smul,sub_zero,hb,sub_zero,PhysicalPhaseSpace.projection_realize m _ (hull_sol Z hD)]
  simp only [map_add,map_smul]
  simpa using (((hasDerivAt_id' t).smul_const (realize m D)).const_add (realize m u))

theorem shell_linearized (h : ∀ k ∈ Z, lenSq k = r) {Y : ℝ → SmoothField}
    {s S : ℝ} (hy : ∀ t ∈ Icc s S, Y t ∈ Modes.hull phases Z)
    {w : SmoothField} (hw : w ∈ Modes.hull phases Z) :
    Linearized Y s S (fun _ => w) := by
  refine ⟨fun _ _ => hull_sol Z hw,?_⟩
  intro m t ht
  rw [← LinearizedVorticityOperator.realize_mixed,mixed_zero
    (Modes.circle_vanishes fourierLaw r h (hy t ht) hw),map_zero,neg_zero]
  exact hasDerivAt_const _ _

theorem mem_hull_image {m : ℕ} {u : SmoothField}
    (h : realize m u ∈ (Modes.hull phases Z).map (realize m)) :
    u ∈ Modes.hull phases Z := by
  obtain ⟨v,hv,he⟩ := h
  exact RealSmoothSobolev.realize_injective m he ▸ hv

theorem shell_returns (h : ∀ k ∈ Z, lenSq k = r) :
    Returns ((Modes.hull phases Z).map (realize 1)) := by
  intro S _ D Y _ _ hy _ h0 _ hD s hs x y hp hx
  have ha := affine_shell h (mem_hull_image h0) (mem_hull_image hD) S
  have he := hy.unique ha le_rfl (by simp)
  have ht (t) (h : t ∈ Icc s S) : Y t ∈ Modes.hull phases Z := by
    rw [he (Icc_subset_Icc_left hs.1 h)]
    exact Submodule.add_mem _ (mem_hull_image h0) (Submodule.smul_mem _ _ (mem_hull_image hD))
  obtain ⟨w,hw,hwx⟩ := hx
  rw [hp.agrees hy hs (shell_linearized h ht hw) hwx]
  exact ⟨w,hw,rfl⟩

theorem generated_shell [Fintype Z] (h : ∀ k ∈ Z, lenSq k = r) :
    generated (Modes.hull phases Z) = (Modes.hull phases Z).map (realize 1) := by
  refine le_antisymm ?_ (Submodule.map_le_iff_le_comap.mpr (generated_admissible _).1)
  apply sInf_le (s := {A | admissible (Modes.hull phases Z) A})
  exact ⟨Submodule.map_le_iff_le_comap.mp le_rfl,hull_closed _,shell_returns h⟩

end Planar.FourierControl
