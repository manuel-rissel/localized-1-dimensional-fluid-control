module

public import SingleControl.PulsePrefix
public import SingleControl.PulseFluxTest
import Mathlib.Tactic.Positivity

/-!
# Flux through an arbitrary observation time

The argument permits the last included pulse to be only partially
completed at the observation time.
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Cartesian.Auxiliary
open Set Real Filter Topology MeasureTheory
open LocalizedBoundary LocalizedBoundary.Spatial
open scoped InnerProductSpace

variable {A Γ : Set Plane} {ι : Type*} [Fintype ι] {p : ι → Slot}
  {h T Δ C : ℝ} {dom : Domain (interior A) Γ} {Z : ℝ → Scalar (interior A)}

def prefixFlux (q : Auxiliary dom T Δ h C p Z) (τ : ℝ) (G : H (interior A)) :=
  ∑ i, ∫ t in Ioc 0 τ ∩ Flux.times (p i).stop (p i).r,
    ⟪Flux.total dom (p i) (q.P i) Z q.Y q.W t,G⟫_ℝ

theorem prefix_bound (q : Auxiliary dom T Δ h C p Z) (ht : 0 ≤ T) (τ : ℝ)
    {G : H (interior A)} {ξ : Scalar (interior A)}
    (he : ∀ z : Scalar (interior A), ⟪Flux.term z q.W,G⟫_ℝ = ⟪z,ξ⟫_ℝ) :
    |q.prefixFlux τ G - drift T p (fun _ => 1) (cut τ Z) ξ| ≤
      C*(C*(3*C))*√√(C*h)*‖G‖ := by
  have d := q.cut_data ht τ
  have hC := q.weights.factor
  simp only [prefixFlux,drift,train,Finset.sum_mul]
  rw [integral_finsetSum _ (fun i _ => (d.slot i ξ).1),← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (Flux.sum_residual q.weights hC q.residual) (norm_nonneg _))
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  let X := Flux.times (p i).stop (p i).r
  have hh := slot_in_time q.packed i
  have hi : IntegrableOn (fun t => (p i).signal t * (1 * ⟪Z t,ξ⟫_ℝ)) (Ioc 0 τ ∩ X) :=
    ((q.cut_data ht T).slot i ξ).1.mono_set (inter_subset_right.trans hh) |>.congr_fun
      (by intro t h; simp [cut,(hh h.2).2]) (measurableSet_Ioc.inter measurableSet_Icc)
  have hd : (∫ t in Icc 0 T, (p i).signal t * (1 * ⟪cut τ Z t,ξ⟫_ℝ)) =
      ∫ t in Ioc 0 τ ∩ X, (p i).signal t * (1 * ⟪Z t,ξ⟫_ℝ) := by
    rw [slot_restrict hh,show (fun t => (p i).signal t * (1 * ⟪cut τ Z t,ξ⟫_ℝ)) =
      (Iic τ).indicator (fun t => (p i).signal t * (1 * ⟪Z t,ξ⟫_ℝ)) by
        funext t
        by_cases h : t ≤ τ <;> simp [cut,h],
      setIntegral_indicator measurableSet_Iic]
    refine Eq.trans ?_ (setIntegral_congr_set (Ioc_ae_eq_Icc.inter EventuallyEq.rfl)).symm
    have hx : X ∩ Iic τ = Icc 0 τ ∩ X := Set.ext (fun t => ⟨fun h => ⟨⟨(hh h.1).1,h.2⟩,h.1⟩,
      fun h => ⟨h.2,h.1.2⟩⟩)
    rw [← hx]
  let R t := Flux.residual dom (q.P i t) (Z t) (q.Y t)
  have hr : IntegrableOn R X := (q.residual i).first
  have hr' : IntegrableOn R (Ioc 0 τ ∩ X) := hr.mono_set inter_subset_right
  have ht' : IntegrableOn (fun t => ⟪Flux.total dom (p i) (q.P i) Z q.Y q.W t,G⟫_ℝ)
      (Ioc 0 τ ∩ X) := by
    apply Integrable.inner_const
    exact (show IntegrableOn (Flux.total dom (p i) (q.P i) Z q.Y q.W) X volume from ((q.residual i).total_bound hC q.driftBound
      (q.measurable.mono_set hh) (q.samples i)).1).mono_set inter_subset_right
  rw [hd,← integral_sub ht' hi,← Real.norm_eq_abs]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (setIntegral_mono_set
    (Integrable.norm hr) (Eventually.of_forall fun _ => norm_nonneg _)
    (Eventually.of_forall (fun _ => @inter_subset_right _ (Ioc 0 τ) X _))) (norm_nonneg _))
  rw [← integral_mul_const]
  apply norm_integral_le_of_norm_le ((Integrable.norm hr').mul_const _)
  apply Eventually.of_forall
  intro t
  dsimp only [Flux.total]
  rw [inner_add_left,real_inner_smul_left,he,one_mul,add_sub_cancel_left]
  exact norm_inner_le_norm _ _

theorem prefix_vanishes {I : ℕ → Type*} [∀ n, Fintype (I n)]
    {p : ∀ n, I n → Slot} {h : ℕ → ℝ} {Z : ℕ → ℝ → Scalar (interior A)}
    (q : ∀ n, Auxiliary dom T Δ (h n) C (p n) (Z n))
    (hT : 0 ≤ T) (hh : Tendsto h atTop (𝓝 0)) {τ : ℝ} (hτ : 0 ≤ τ)
    (hs : ∀ n, ∀ t ∈ Icc 0 T, ‖recover dom (Z n t)‖ ≤ C)
    (hW : ∀ n, (q n).W = (q 0).W) (G : H (interior A)) :
    Tendsto (fun n => (q n).prefixFlux τ G) atTop (𝓝 0) := by
  have hC := (q 0).weights.factor
  obtain ⟨ξ,hξ⟩ := Flux.scalar_test hC (q 0).driftBound G
  have hd := drift_prefix q hT hh hτ hs ξ
  have he : Tendsto (fun n => C*(C*(3*C))*√√(C*h n)*‖G‖) atTop (𝓝 0) := by
    simpa using ((((hh.const_mul C).sqrt).sqrt).const_mul (C*(C*(3*C)))).mul_const ‖G‖
  have hres : Tendsto (fun n => (q n).prefixFlux τ G -
      drift T (p n) (fun _ => 1) (cut τ (Z n)) ξ) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [he.eventually (gt_mem_nhds hε)] with n hn
    rw [Real.dist_eq,sub_zero]
    exact ((q n).prefix_bound hT τ (by intro z; rw [hW n,hξ])).trans_lt hn
  simpa using hres.add hd

end SingleControl.Pulse.Cartesian.Auxiliary
