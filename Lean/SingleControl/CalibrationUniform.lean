module
public import SingleControl.CalibrationVariation
public import SingleControl.PulseFixedEstimate
public import SingleControl.PulseUniform
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity

/-! # Mesh-independent energy, sample sums and total variation -/

@[expose] public noncomputable section
namespace SingleControl.Calibration
open Set Real Filter Topology MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse SingleControl.Pulse.Cartesian SingleControl.Cone.Rough
open scoped InnerProductSpace
set_option maxHeartbeats 1450000

variable {Γ Ω : Set Plane} {ι : Type*} [Fintype ι] {p : ι → Slot}
  {T M K h γ β C Δ : ℝ}

namespace Grid
variable {dom : Domain Ω Γ} {Z : ℝ → (Scalar Ω)} {l : VelocityInterpolation Ω K}
  {G : Load Ω T} {u : V Ω T}
  (q : Grid dom T Δ γ h β C p Z l G u)



theorem drift_norm {B : V Ω T →L[ℝ] Load Ω T} (hb : Bounded B M)
    (hm : 0 ≤ M) (v : V Ω T) : ‖B v‖ ≤ M*‖val Ω‖*‖v‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [hb v] with t ht
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun z => ?_)
  rw [Real.norm_eq_abs]
  refine (ht z).trans ?_
  exact (mul_le_mul_of_nonneg_left ((val Ω).le_opNorm z)
    (show 0 ≤ M*‖v t‖ by positivity)).trans_eq (by ring)

structure Controlled (L N : ℝ) : Prop where
  energy : ∀ t ∈ Icc 0 T, ‖q.U t‖ ≤ L
  curl : ‖(curl Ω).compLpL 2 (time T) u‖ ≤ L
  weights : Weights h N N p q.S
  variation : ∀ w : Scalar Ω,
    Variation T (cost dom C N w) (fun t => ⟪q.U t,recover dom w⟫_ℝ)

theorem uniform (dom : Domain Ω Γ) (hT : 0 ≤ T) (hγ : 0 < γ) (hβ : 0 ≤ β)
    (hc : 0 ≤ C) (hm : 0 ≤ M) (X₀ K : ℝ) :
    ∃ L ≥ 0, ∃ N ≥ 0, ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ {ι : Type} [Fintype ι]
      {Δ : ℝ} {p : ι → Slot} {Z : ℝ → Scalar Ω} {l : VelocityInterpolation Ω K}
      {B : V Ω T →L[ℝ] Load Ω T} {F : Load Ω T} {u : V Ω T},
      ∀ q : Grid dom T Δ γ h β C p Z l (F+B u) u,
        Bounded B M → ‖q.U 0‖ ≤ X₀ → ‖F‖ ≤ X₀ → q.Controlled L N := by
  refine (Kinetic.uniform dom hT hγ hβ hc M X₀).elim ?_
  intro L hL
  have hl := hL.2
  let R := ceiling dom T K (√L) X₀ (M*‖val Ω‖)
  let N := max C (max (β*(T/γ+L)) (max (T/γ) R))
  have hC : C ≤ N := le_max_left _ _
  have ht : T/γ ≤ N := le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  have hr : R ≤ N := le_max_of_le_right (le_max_of_le_right (le_max_right _ _))
  have hs : β*(T/γ+L) ≤ N := le_max_of_le_right (le_max_left _ _)
  refine ⟨√L,sqrt_nonneg _,N,hc.trans hC,?_⟩
  filter_upwards [hl] with h hh
  intro ι _ Δ p Z l B F u q hb hx hf
  have hq := hh ι p q.S K l B F u q.R q.U q.increment
    (Grid.kinetic (B := B) (F := F) q) hb hx hf
  have hv := hq.1
  have hu := hq.2.1
  have hs' := hq.2.2
  have hw := q.to_weights hs' hs hC hT ht
  refine ⟨hv,hu,hw,?_⟩
  exact q.variation hT hw hv ((rate_ceiling (F := F) (u := u) dom K B
    (mul_nonneg hm (norm_nonneg (val Ω))) (drift_norm hb hm) hf hu).trans hr)

end Grid

end SingleControl.Calibration
