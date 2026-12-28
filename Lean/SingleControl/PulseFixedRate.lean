module

public import SingleControl.PulseFixedAux
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform bound on the regular part of the rate
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Cartesian
open Set Real Filter Topology MeasureTheory
open LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Cone.Rough
open scoped InnerProductSpace

set_option maxHeartbeats 550000

variable {Ω Γ : Set Plane} {ι : Type*} [Fintype ι] {p : ι → Slot} {T M K h γ β C : ℝ}
  {B : V Ω T →L[ℝ] Load Ω T} {R : ι → ℝ → H Ω} {u : V Ω T}
  {l : VelocityInterpolation Ω K} {F : Load Ω T} {U : ℝ → H Ω}
  {d : ι → H Ω} {S : ι → ℝ} {dom : Domain Ω Γ}

private theorem operator_bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : Lp E 2 (time T) →L[ℝ] Lp (E →L[ℝ] ℝ) 2 (time T)) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ u, ‖B u‖ ≤ D*‖u‖ :=
  ⟨‖B‖,norm_nonneg B,B.le_opNorm⟩

theorem rough_bound (B : V Ω T →L[ℝ] Load Ω T) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ u, ‖B u‖ ≤ D*‖u‖ := operator_bound B

theorem inverse_time (dom : Domain Ω Γ) (u : V Ω T) :
    ‖u‖ ≤ inverseNorm dom * ‖(curl Ω).compLpL 2 (time T) u‖ := by
  let R := (reconstruction dom.curl_bijective).toContinuousLinearMap
  have he : R.compLpL 2 (time T) ((curl Ω).compLpL 2 (time T) u) = u := by
    apply Lp.ext
    filter_upwards [R.coeFn_compLpL ((curl Ω).compLpL 2 (time T) u),
      (curl Ω).coeFn_compLpL u] with r hr hr'
    rw [hr,hr']
    exact reconstruction_curl dom.curl_bijective _
  exact (congrArg norm he.symm).trans_le (R.norm_compLp_le _)

def ceiling (dom : Domain Ω Γ) (T K L X B₀ : ℝ) :=
  rateCost dom K L * (T+L^2+(X+B₀*(inverseNorm dom * L))^2)

theorem rate_ceiling (dom : Domain Ω Γ) (K : ℝ) {X L : ℝ}
    (B : V Ω T →L[ℝ] Load Ω T) {D : ℝ} (hd : 0 ≤ D)
    (hb : ∀ v, ‖B v‖ ≤ D*‖v‖) (hf : ‖F‖ ≤ X)
    (hu : ‖(curl Ω).compLpL 2 (time T) u‖ ≤ L) :
    rateCost dom K L * (T+‖(curl Ω).compLpL 2 (time T) u‖^2+‖F+B u‖^2)
      ≤ ceiling dom T K L X D := by
  have hL := (norm_nonneg _).trans hu
  have hi : 0 ≤ inverseNorm dom := by unfold inverseNorm; positivity
  have h : 0 ≤ rateCost dom K L := by unfold rateCost inverseNorm; positivity
  have ha := (hb u).trans (mul_le_mul_of_nonneg_left ((inverse_time dom u).trans
    (mul_le_mul_of_nonneg_left hu hi)) hd)
  have hs := (norm_add_le F (B u)).trans (add_le_add hf ha)
  exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl
    (pow_le_pow_left₀ (norm_nonneg _) hu 2)) (pow_le_pow_left₀ (norm_nonneg _) hs 2)) h

end SingleControl.Pulse.Cartesian
