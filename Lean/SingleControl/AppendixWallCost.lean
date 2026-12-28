module
public import SingleControl.PulseGridSlices
public import SingleControl.ConeHeatObserved

/-! # Uniform slice cost with independent time-dependent vorticity boundary data -/

@[expose] public noncomputable section
namespace SingleControl.AppendixWall
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff Topology InnerProductSpace

open SingleControl.Pulse SingleControl.Pulse.Cartesian
open SingleControl.Cone.Rough SingleControl.Pulse.Cartesian.SlotEnergy
open Planar.FreeControl (Trace)

variable {Ω Γ : Set Plane} {W Z z : Scalar Ω} {D P G V J H₀ T₀ : H Ω}
  {a b B C R : ℝ} {dom : Domain Ω Γ}

def baseCost (dom : Domain Ω Γ) (V : H Ω) (B C : ℝ) :=
  B * (‖recover dom‖ * B + Real.sqrt C + B * ‖V‖)

def cost (dom : Domain Ω Γ) (V : H Ω) (B C b : ℝ) :=
  baseCost dom V B C + B * ‖V‖ * ‖b‖

theorem cost_nonneg (dom : Domain Ω Γ) (V : H Ω) (hB : 0 ≤ B) (C b : ℝ) :
    0 ≤ cost dom V B C b := by unfold cost baseCost; positivity

private theorem wind_estimate (hB : 0 ≤ B) (ha : |a| ≤ B) (hz : ‖z‖ ≤ B)
    (hw : ‖recover dom (W-Z)‖^2 ≤ C) (hr : B * ‖recover dom‖ ≤ R) :
    B * ‖air dom W V (a+b)‖ ≤ cost dom V B C b + R * ‖Z-z‖ := by
  have hZ : ‖Z‖ ≤ ‖Z-z‖ + B :=
    (norm_le_norm_sub_add Z z).trans (add_le_add le_rfl hz)
  have hW : ‖recover dom W‖ ≤ ‖recover dom‖*(‖Z-z‖+B) + Real.sqrt C := by
    have hh := norm_le_norm_sub_add (recover dom W) (recover dom Z)
    rw [← map_sub,add_comm] at hh
    exact hh.trans (add_le_add (((recover dom).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left hZ (norm_nonneg _))) (Real.le_sqrt_of_sq_le hw))
  have hV : ‖(a+b) • V‖ ≤ (B+‖b‖)*‖V‖ := by
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right ((norm_add_le a b).trans
      (add_le_add (by rwa [Real.norm_eq_abs]) le_rfl)) (norm_nonneg _)
  refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hW hV)) hB).trans ?_
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_right hr (norm_nonneg _)))
  unfold cost baseCost
  exact le_of_eq (by ring)

/-- The lift g(t) may vary independently of a(t). Its time derivative is
represented by a weak flux T₀ and included in the ordinary body term. -/
theorem transport (h : Wind V) (hl : SmoothLift z D B)
    (hg : DirichletGraph (Z-z) (G-D)) (ha : |a| ≤ B) (hz : ‖z‖ ≤ B)
    (hw : ‖recover dom (W-Z)‖^2 ≤ C) (hr : B * ‖recover dom‖ ≤ R)
    (ht : Transports Z (air dom W V (a+b)) (P-J)) (H₀ T₀ : H Ω) :
    TransportLaw (Z-z) (G-D) (P-G+H₀-T₀) (H₀-D-T₀) J (cost dom V B C b) R := by
  have he : Transports (Z-z+(1:ℝ) • z) (air dom W V (a+b)) (P-J) := by
    rwa [one_smul,sub_add_cancel]
  have hf := h.remove hl hg he
  rw [one_smul] at hf
  refine ⟨_,Flux.term z (air dom W V (a+b)),hf,?_,by abel⟩
  exact (hl.pairing (h.air_free dom W (a+b)) hg).trans
    (mul_le_mul_of_nonneg_left (wind_estimate hl.nonneg ha hz hw hr) (norm_nonneg _))

end SingleControl.AppendixWall
