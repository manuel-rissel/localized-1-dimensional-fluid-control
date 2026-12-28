module

public import SingleControl.PulseAuxiliary
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Decomposition of the tested flux for a train

The fixed spatial test G and the bounded drift W give a single L²
scalar test. This identifies precisely the ordinary signed drift in
the velocity balance. The remaining pairing uses the nonlinear residual.
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Cartesian
open Set Real Filter Topology MeasureTheory
open LocalizedBoundary LocalizedBoundary.Spatial
open scoped InnerProductSpace

variable {Ω A Γ : Set Plane} {ι : Type*} [Fintype ι] {p : ι → Slot}
  {h T Δ C R : ℝ} {dom : Domain (interior A) Γ} {Z : ℝ → Scalar (interior A)}
  {ρ : ℝ → ℝ}

theorem Flux.scalar_test {W : H Ω} (hC : 0 ≤ C)
    (hW : ∀ᵐ x ∂volume.restrict Ω, ‖W x‖ ≤ C) (G : H Ω) :
    ∃ ξ : Scalar Ω, ∀ z : Scalar Ω, ⟪term z W,G⟫_ℝ = ⟪z,ξ⟫_ℝ := by
  let f x := ⟪W x,G x⟫_ℝ
  have hf : MemLp f 2 (volume.restrict Ω) := by
    apply ((Lp.memLp G).norm.const_mul C).mono'
      ((Lp.aestronglyMeasurable W).inner (Lp.aestronglyMeasurable G))
    filter_upwards [hW] with x hx
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))
  refine ⟨hf.toLp f,fun z => ?_⟩
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(bounded z hC hW).1.ae,hf.coeFn_toLp] with x hx hy
  rw [hx,hy,real_inner_smul_left,Real.inner_apply,mul_comm]

theorem Flux.weighted_integrable {F : ℝ → H Ω} {s : Set ℝ} (hs : MeasurableSet s)
    (hi : IntegrableOn F s) (hr : Continuous ρ) (hb : ∀ t ∈ s, |ρ t| ≤ R) (G : H Ω) :
    IntegrableOn (fun t => ⟪F t,ρ t • G⟫_ℝ) s := by
  apply ((Integrable.norm hi).mul_const (R*‖G‖)).mono'
    (hi.aestronglyMeasurable.inner (hr.smul continuous_const).aestronglyMeasurable)
  filter_upwards [ae_restrict_mem hs] with t ht
  refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  rw [norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hb _ ht) (norm_nonneg _)

def Auxiliary.testedFlux (q : Auxiliary dom T Δ h C p Z) (ρ : ℝ → ℝ) (G : H (interior A)) :=
  ∑ i, ∫ t in Flux.times (p i).stop (p i).r,
    ρ t * ⟪Flux.total dom (p i) (q.P i) Z q.Y q.W t,G⟫_ℝ

theorem Auxiliary.split_flux (q : Auxiliary dom T Δ h C p Z) (ht : 0 ≤ T)
    (hr : Continuous ρ) (hb : ∀ t ∈ Icc 0 T, |ρ t| ≤ R)
    {G : H (interior A)} {ξ : Scalar (interior A)}
    (he : ∀ z : Scalar (interior A), ⟪Flux.term z q.W,G⟫_ℝ = ⟪z,ξ⟫_ℝ) :
    q.testedFlux ρ G = drift T p ρ Z ξ + ∑ i, ∫ t in Flux.times (p i).stop (p i).r,
      ⟪Flux.residual dom (q.P i t) (Z t) (q.Y t),ρ t • G⟫_ℝ := by
  have d := q.weights.drift_data ht q.packed hr hb q.measurable q.samples
  simp only [testedFlux,drift,train,Finset.sum_mul]
  rw [integral_finsetSum _ (fun i _ => (d.slot i ξ).1),← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hh := slot_in_time q.packed i
  rw [slot_restrict hh,← integral_add ((d.slot i ξ).1.mono_set hh)
    (Flux.weighted_integrable measurableSet_Icc (q.residual i).first hr
      (fun t h => hb t (hh h)) G)]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro t
  dsimp only [Flux.total]
  rw [inner_add_left,real_inner_smul_left,he,real_inner_smul_right]
  ring

end SingleControl.Pulse.Cartesian
