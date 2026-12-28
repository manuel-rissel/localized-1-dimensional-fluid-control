module
public import SingleControl.CalibrationShift
public import SingleControl.CalibrationAdjoint
public import SingleControl.PulseResidualLimit
public import SingleControl.CalibrationSignedBounds
public import SingleControl.CalibrationRemainder
public import SingleControl.PulseFixedAux
public import SingleControl.MeshRate
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Extending the shifted test limit to every test curl -/

@[expose] public noncomputable section
namespace SingleControl.Calibration
open Set Real Filter Topology MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse SingleControl.Pulse.Cartesian SingleControl.Cone.Rough
open scoped InnerProductSpace
set_option maxHeartbeats 850000

open SingleControl.Pulse.Cartesian.Flux
variable {Γ A : Set Plane} {ι : Type*} [Fintype ι] {p : ι → Slot}
  {T K h γ β C Δ : ℝ}

variable {dom : Domain (interior A) Γ} {old moved : ι → Scalar (interior A)} {S : ι → ℝ} {N : ℝ}
  {M : Scalar (interior A) →L[ℝ] H (interior A)}

variable {I : ℕ → Type} [∀ n, Fintype (I n)]
  {p : ∀ n, I n → Slot} {old moved : ∀ n, I n → Scalar (interior A)}
  {S : ∀ n, I n → ℝ} {h : ℕ → ℝ}
  {L δ : ℝ} {E : Set Plane} {f : Frame L} {V : Plane → Plane}

def defect (dom : Domain (interior A) Γ) (p : ι → Slot) (old moved : ι → Scalar (interior A))
    (h t : ℝ) (M : Scalar (interior A) →L[ℝ] H (interior A)) (w : Scalar (interior A)) : ℝ :=
  shifted dom p old moved t w + weighted p old h t (derivative dom M w)

def Expansion (A : Set Plane) (h : ℕ → ℝ) (U : ℕ → Set Plane) (F : ℕ → Plane → Plane)
    (V : Plane → Plane) : Prop :=
  ∀ ξ : Plane → ℝ, ContDiff ℝ (⊤ : ℕ∞) ξ → (∀ x ∈ frontier A, ξ x = 0) →
    ∃ (d : Scalar (interior A)) (r : ℕ → Scalar (interior A)),
      (⇑d =ᵐ[volume.restrict (interior A)] fun x => fderiv ℝ ξ x (V x)) ∧
      Tendsto r atTop (𝓝 d) ∧
      ∀ᶠ n in atTop, Motion.testShift (U n) (F n) ξ =ᵐ[volume.restrict (interior A)] fun x => h n*r n x

theorem defect_limit (tube : Tube f A E δ) (dom : Domain (interior A) Γ)
    (hM : ∀ u : Scalar (interior A), ⇑(M u) =ᵐ[volume.restrict (interior A)] fun x => u x • vector (V x))
    (hc : 0 ≤ C) (hw : ∀ n, Weights (h n) N N (p n) (S n))
    (ho : ∀ n i, ‖old n i‖ ≤ S n i)
    (hd : ∀ n i, ‖recover dom (moved n i-old n i)‖ ≤ C*h n*S n i)
    {U R : ℕ → Set Plane} {F : ℕ → Plane → Plane} {Y : ℕ → ℝ}
    (hs : ∀ n, Motion.Step (interior A) (U n) (R n) (F n) (Y n))
    (hm : ∀ n i, Motion.Moves (U n) (R n) (F n) (old n i) (moved n i))
    (he : Expansion A h U F V) (t : ℝ) (w : Scalar (interior A)) :
    Tendsto (fun n => defect dom (p n) (old n) (moved n) (h n) t M w)
      atTop (𝓝 0) := by
  apply test_dense_limit (M := C*(2*N)*‖recover dom‖ + 2*N*‖derivative dom M‖)
    (F := fun n => defect dom (p n) (old n) (moved n) (h n) t M) dom.isOpen
  · refine Eventually.of_forall fun n a b => ?_
    rw [defect,defect,add_sub_add_comm,weighted_sub,← map_sub,add_mul,mul_assoc (2*N)]
    exact (abs_add_le _ _).trans (add_le_add (shift_lip (hw n) hc (hd n) t a b)
      ((weighted_bound (hw n) (ho n) _ _).trans (mul_le_mul_of_nonneg_left
        ((derivative dom M).le_opNorm _) (mul_nonneg (by norm_num) (hw n).factor))))
  intro a
  obtain ⟨ξ,hξ,hz,ha⟩ := tube.test_stream dom a
  obtain ⟨d,r,hv,hr,hh⟩ := he ξ hξ hz
  have hu : ⇑(potentialMap dom a) =ᵐ[volume.restrict (interior A)] ξ := by
    rw [← ha,tube.inverse_test dom _ hz]
    exact scalar_ae tube.compact hξ.continuous.continuousOn
  have hM' := smooth_derivative tube dom hM hξ hz d hv
  rw [ha] at hM'
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (show Tendsto (fun n => (2*N)*‖d-r n‖) atTop (𝓝 0) from by
      simpa using ((tendsto_const_nhds.sub hr).norm.const_mul (2*N) :
        Tendsto (fun n => (2*N)*‖d-r n‖) atTop (𝓝 ((2*N)*‖d-d‖))))
  filter_upwards [hh] with n hn
  rw [sub_zero,Real.norm_eq_abs,defect,shift_exact (hs n) (hm n) hu hn,
    hM',neg_add_eq_sub,weighted_sub]
  exact weighted_bound (hw n) (ho n) _ _

end SingleControl.Calibration
