module

public import SingleControl.PulsePrefixPackets
public import SingleControl.PulsePrefixFlux
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Extension from smooth stream tests to the energy space

Every compactly supported smooth curl is the Laplacian of a smooth
Dirichlet stream. The uniform packet potential estimate then extends
the cumulative pairing limit to all L² curls.
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Cartesian
open Set Real Filter Topology MeasureTheory
open LocalizedBoundary LocalizedBoundary.Spatial
open scoped InnerProductSpace

variable {A E Γ : Set Plane} {ι : Type*} [Fintype ι] {p : ι → Slot}
  {L δ h T Δ C τ : ℝ} {dom : Domain (interior A) Γ} {Z : ℝ → Scalar (interior A)}
  {f : Frame L}

theorem Tube.test_stream (tube : Tube f A E δ) (dom : Domain (interior A) Γ)
    (a : TestSpace (interior A)) :
    ∃ (ξ : Plane → ℝ) (hξ : ContDiff ℝ (⊤ : ℕ∞) ξ), (∀ x ∈ frontier A, ξ x = 0) ∧
      tube.laplaceTest (hξ.of_le (by simp)) = a.val := by
  have ha := representative_represents a
  obtain ⟨ξ,hξ,hw,he,_⟩ := dom.smooth_stream ha.1 ha.2.2.2.symm
  rw [tube.wall_interior] at hw
  refine ⟨ξ,hξ,hw,?_⟩
  apply Lp.ext
  filter_upwards [scalar_ae tube.compact (laplace_continuous
    (show ContDiff ℝ 2 ξ from hξ.of_le (by simp))).continuousOn,
    ha.2.2.2,ae_restrict_mem dom.isOpen.measurableSet] with x hx hy hz
  exact hx.trans ((he x hz).trans hy)

namespace Auxiliary

def prefixJump (q : Auxiliary dom T Δ h C p Z) (τ : ℝ) (w : Scalar (interior A)) :=
  ∑ i, if (p i).stop ≤ τ then jumpPair dom q.old q.moved q.incoming w i else 0

theorem prefix_identity (q : Auxiliary dom T Δ h C p Z) (hid : q.moved = q.old)
    (τ : ℝ) (w : Scalar (interior A)) :
    q.prefixJump τ w = ∑ i, if (p i).stop ≤ τ then
      ⟪recover dom (q.incoming i),recover dom w⟫_ℝ else 0 := by
  simp only [prefixJump,jumpPair,hid,map_add,add_sub_cancel_left]

theorem prefix_lipschitz (q : Auxiliary dom T Δ h C p Z) (hid : q.moved = q.old)
    (τ : ℝ) (w v : Scalar (interior A)) :
    |q.prefixJump τ w - q.prefixJump τ v| ≤
      C*(C*C)*√(volume.real (interior A))*‖w-v‖ := by
  have hC := q.weights.factor
  have hh := q.weights.step
  rw [q.prefix_identity hid,q.prefix_identity hid,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hs := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left q.weights.count hC) hC) (sqrt_nonneg (volume.real (interior A))))
    (norm_nonneg (w-v))
  refine le_trans ?_ hs
  rw [Finset.mul_sum,Finset.mul_sum,Finset.sum_mul,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  by_cases hτ : (p i).stop ≤ τ
  · rw [ite_eq_left hτ,ite_eq_left hτ,← inner_sub_right,← map_sub]
    exact ((q.packet i).dual _).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (q.weights.radius i) hC) (sqrt_nonneg _)) (norm_nonneg _))
  · rw [ite_eq_right hτ,ite_eq_right hτ,sub_zero,abs_zero]
    positivity

theorem prefix_dense {I : ℕ → Type*} [∀ n, Fintype (I n)]
    {p : ∀ n, I n → Slot} {h : ℕ → ℝ} {Z : ℕ → ℝ → Scalar (interior A)}
    (q : ∀ n, Auxiliary dom T Δ (h n) C (p n) (Z n)) (hid : ∀ n, (q n).moved = (q n).old)
    (D : Scalar (interior A) →L[ℝ] ℝ)
    (hv : ∀ a : TestSpace (interior A),
      Tendsto (fun n => (q n).prefixJump τ a) atTop (𝓝 (D a))) (w : Scalar (interior A)) :
    Tendsto (fun n => (q n).prefixJump τ w) atTop (𝓝 (D w)) := by
  let K := C*(C*C)*√(volume.real (interior A))
  have he (n : ℕ) (a b : Scalar (interior A)) :
      |((q n).prefixJump τ a - D a) - ((q n).prefixJump τ b - D b)| ≤
        (K + ‖D‖)*‖a-b‖ := by
    rw [sub_sub_sub_comm,← map_sub,add_mul]
    refine (abs_sub _ _).trans (add_le_add ((q n).prefix_lipschitz (hid n) τ a b) ?_)
    rw [← Real.norm_eq_abs]
    exact D.le_opNorm _
  have hh := test_dense_limit dom.isOpen (F := fun n w => (q n).prefixJump τ w - D w)
    (Eventually.of_forall he) (fun a => by simpa using (hv a).sub_const (D a)) w
  simpa using hh.add_const (D w)

end Auxiliary
end SingleControl.Pulse.Cartesian
