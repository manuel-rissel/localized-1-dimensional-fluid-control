module

public import SingleControl.ClockLoss
public import SingleControl.ClockProgram
public import SingleControl.ConeSignals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Abel

/-!
# A uniform time L² bound for compensated levels
-/

@[expose] public noncomputable section
namespace SingleControl.Clock
open MeasureTheory Pulse Cone.Rough
open Set Filter Topology
open LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Pulse.Cartesian
open scoped ContDiff

set_option maxHeartbeats 700000


variable {T a b h ρ R d M : ℝ} {n : ℕ}
  {σ : Fin n → Pulse.Slot} {f : ℝ → ℝ} {I : Set ℝ}
  {K : Type} [TopologicalSpace K] {A : K → ℝ → ℝ}
  {U : K → Lp ℝ 2 (time T)}

theorem Timing.level_error (m : Timing T a b h ρ σ)
    (hf : Continuous f) (hM : 0 ≤ M) (hb : ∀ t ∈ Icc 0 T, |f t| ≤ M)
    {u v z : Lp ℝ 2 (time T)} (hu : ⇑u =ᵐ[time T] level T a ρ d σ f)
    (hv : ⇑v =ᵐ[time T] f + d • refund a) (hz : ⇑z =ᵐ[time T] refund a) :
    ‖u-v‖ ≤ Real.sqrt (n*(4*ρ^2)*M^2) + n*(4*ρ^2)*M*‖z‖ := by
  let c := loss ρ T σ f
  let w := v-u+c • z
  have he : ⇑w =ᵐ[time T] (f-f*mask ρ σ) := by
    filter_upwards [Lp.coeFn_add (v-u) (c • z),Lp.coeFn_sub v u,Lp.coeFn_smul c z,
      hu,hv,hz] with t ha hs hc hu' hv' hz'
    unfold w
    rw [ha,Pi.add_apply,hs,Pi.sub_apply,hc,Pi.smul_apply,hu',hv',hz']
    simp only [level,adjusted,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,c]
    ring
  have hw : ‖w‖^2 ≤ n*(4*ρ^2)*M^2 := by
    rw [Lp.norm_sq_eq_integral_norm_sq]
    refine le_trans (le_of_eq (integral_congr_ae ?_)) (m.loss_squared hf hb)
    filter_upwards [he] with t ht
    rw [ht,Pi.sub_apply]
  rw [← show c • z-w = u-v by unfold w; abel]
  refine (norm_sub_le _ _).trans ?_
  rw [add_comm, norm_smul,Real.norm_eq_abs]
  exact add_le_add (Real.le_sqrt_of_sq_le hw) (mul_le_mul_of_nonneg_right
    (m.loss_bound hf hM hb (right_mem_Icc.mpr m.time_pos.le)) (norm_nonneg _))

end SingleControl.Clock
