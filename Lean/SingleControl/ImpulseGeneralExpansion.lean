module
public import SingleControl.ImpulseGeneralShift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Uniform weak consistency of the displaced old vorticities -/

@[expose] public noncomputable section
namespace SingleControl.ImpulseGeneral
open Set Real Filter Topology MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse SingleControl.Pulse.Cartesian SingleControl.Pulse.Cylinder
open scoped ContDiff InnerProductSpace
open SingleControl.Cone.Rough
open SingleControl.Calibration (Cut Grid derivative integrated signedSamples fresh shifted)
variable {A E Γ Ω : Set Plane} {B C D J K L N R T t γ δ β : ℝ} {f : Frame J}
  {κ : ℕ → Type} [∀ n, Fintype (κ n)] {m : ℕ}
  {p : ∀ n, κ n × Fin m → Slot} {h : ℕ → ℝ}
  {Y : Plane → Plane} {V₀ : H (interior A)} {dom : Domain (interior A) Γ}
  {l : VelocityInterpolation (interior A) K} {G : ℕ → Load (interior A) T}
  {P : ℕ → V (interior A) T →L[ℝ] Load (interior A) T}
  {q : ∀ n, Cut dom T T γ (h n) β C (p n) l (G n) (P n)}

variable {η : Type} [Fintype η]
variable {M : Fields (interior A) η} {w : ∀ n, η → κ n × Fin m → ℝ}

/-- The test expansion is an L² statement before pairing against the old state.
The remainder after division by h tends to zero uniformly in all slots. -/
def Expansion (A : Set Plane) (h : ℕ → ℝ) (M : Fields (interior A) η)
    (w : ∀ n, η → κ n × Fin m → ℝ)
    (S : ∀ n, κ n × Fin m → Set Plane)
    (F : ∀ n, κ n × Fin m → Plane → Plane) : Prop :=
  ∀ ξ : Plane → ℝ, ContDiff ℝ ∞ ξ → (∀ x ∈ frontier A, ξ x = 0) →
    ∃ (d : η → Scalar (interior A)) (ε : ℕ → ℝ),
      (∀ j, ⇑(d j) =ᵐ[volume.restrict (interior A)] fun x => fderiv ℝ ξ x (M.value j x)) ∧
      Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ n in atTop, 0 ≤ ε n ∧ ∀ i,
        ∃ e : Scalar (interior A), ‖e‖ ≤ ε n ∧
          Motion.testShift (S n i) (F n i) ξ =ᵐ[volume.restrict (interior A)] fun x =>
            h n * ((∑ j, w n j i • d j) + e : Scalar (interior A)) x

variable {S : ∀ n, κ n × Fin m → Set Plane} {F : ∀ n, κ n × Fin m → Plane → Plane}

structure Displaced (q : ∀ n, Cut dom T T γ (h n) β C (p n) l (G n) (P n))
    (M : Fields (interior A) η) (w : ∀ n, η → κ n × Fin m → ℝ) (R : ℝ) : Prop where
  nonneg : 0 ≤ R
  bound : ∀ n j i, |w n j i| ≤ R
  motion : ∃ (S D : ∀ n, κ n × Fin m → Set Plane)
      (F : ∀ n, κ n × Fin m → Plane → Plane) (b : ℕ → ℝ),
    (∀ n i, Motion.Step (interior A) (S n i) (D n i) (F n i) (b n)) ∧
    (∀ n i, Motion.Moves (S n i) (D n i) (F n i) ((q n).old i) ((q n).moved i)) ∧
    Expansion A h M w S F

theorem shift_limit (tube : Tube f A E δ) (a : ∀ n, Prepared (q n) D L N)
    (d : Displaced q M w R) (t : ℝ) (z : Scalar (interior A)) :
    Tendsto (fun n => shifted dom (p n) (q n).old (q n).moved t z +
       movedSum dom (p n) (q n).old (h n) t M (w n) z) atTop (𝓝 0) := by
  apply test_dense_limit
    (M := C*(2*N)*‖recover dom‖ + ∑ j, R*(2*N)*‖derivative dom (M.op j)‖)
    (F := fun n z => shifted dom (p n) (q n).old (q n).moved t z +
       movedSum dom (p n) (q n).old (h n) t M (w n) z) dom.isOpen
  · refine Eventually.of_forall fun n x y => ?_
    rw [add_sub_add_comm,add_mul]
    exact (abs_add_le _ _).trans (add_le_add
      (Calibration.shift_lip (a n).uniform.weights (q n).nn (q n).displacement t x y)
      (moved_lip dom (a n).uniform.weights (a n).samples M t d.nonneg (d.bound n) x y))
  intro v
  obtain ⟨S,D',F,b,hs,hm,he⟩ := d.motion
  obtain ⟨ξ,hξ,hz,hv⟩ := tube.test_stream dom v
  obtain ⟨y,ε,hy,hε,hr⟩ := he ξ hξ hz
  have hu : ⇑(potentialMap dom v) =ᵐ[volume.restrict (interior A)] ξ := by
    rw [← hv,tube.inverse_test dom _ hz]
    exact scalar_ae tube.compact hξ.continuous.continuousOn
  have hd (j) : derivative dom (M.op j) v = y j := by
    rw [← hv]
    exact Calibration.smooth_derivative tube dom (M.acts j) hξ hz (y j) (hy j)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (show Tendsto (fun n => (2*N)*ε n) atTop (𝓝 0) from by simpa using hε.const_mul (2*N))
  filter_upwards [hr] with n hn
  choose e hbound heq using hn.2
  rw [Real.norm_eq_abs]
  refine variable_shift hn.1 hbound M (w n) _ _ (a n).uniform.weights (a n).samples ?_
  intro i
  refine shift_one (hs n i) (hm n i) hu ?_
  simp only [hd]
  exact heq i

def cellMovement (dom : Domain (interior A) Γ) {κ : Type} [Fintype κ]
    {p : κ × Fin m → Slot} {h : ℝ} (c : Cells T h p)
    (v : V (interior A) T) (t : ℝ) (M : Fields (interior A) η)
    (w : η → κ × Fin m → ℝ) (z : Scalar (interior A)) :=
  ∑ j, cellSum c v t (w j) (derivative dom (M.op j) z)

theorem shift_averaged (tube : Tube f A E δ) (a : ∀ n, Prepared (q n) D L N)
    (c : ∀ n, Cells T (h n) (p n)) (hh : Tendsto h atTop (𝓝 0))
    (d : Displaced q M w R) (ht : t ∈ Icc 0 T) (z : Scalar (interior A)) :
    Tendsto (fun n => shifted dom (p n) (q n).old (q n).moved t z +
       cellMovement dom (c n) (q n).jet t M (w n) z) atTop (𝓝 0) := by
  have hu := shift_limit tube a d t z
  have hv : Tendsto (fun n => movedSum dom (p n) (q n).old (h n) t M (w n) z -
      cellMovement dom (c n) (q n).jet t M (w n) z) atTop (𝓝 0) := by
    simp only [movedSum,cellMovement,← Finset.sum_sub_distrib]
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun j _ =>
      point_average a c hh ht d.nonneg (fun n => d.bound n j) (derivative dom (M.op j) z))
  simpa only [add_sub_assoc,sub_sub_cancel,sub_zero] using hu.sub hv

end SingleControl.ImpulseGeneral
