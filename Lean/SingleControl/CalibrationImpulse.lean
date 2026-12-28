module
public import SingleControl.CalibrationCutGrid
public import SingleControl.PulseResidualLimit
public import SingleControl.CalibrationSignedBounds
public import SingleControl.CalibrationRemainder
public import SingleControl.PulseFixedAux
public import SingleControl.MeshRate
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Incoming, old-fluid, signed-drift and remainder terms -/

@[expose] public noncomputable section
namespace SingleControl.Calibration
open Set Real Filter Topology MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse SingleControl.Pulse.Cartesian SingleControl.Cone.Rough
open scoped InnerProductSpace
set_option maxHeartbeats 850000

open SingleControl.Pulse.Cartesian.Flux
variable {Γ A : Set Plane} {ι : Type*} [Fintype ι] {p : ι → Slot}
  {T K h γ β C Δ : ℝ}

variable {dom : Domain (interior A) Γ} {l : VelocityInterpolation (interior A) K}
  {G : Load (interior A) T} {B : Cone.Rough.V (interior A) T →L[ℝ] Load (interior A) T}
variable {D : ℝ} {q : Cut dom T Δ γ h β C p l G B}
  {v : Cone.Rough.V (interior A) T}

def fresh (dom : Domain (interior A) Γ) (p : ι → Slot) (incoming : ι → Scalar (interior A)) (t : ℝ)
    (w : Scalar (interior A)) :=
  ∑ i, if (p i).stop ≤ t then ⟪recover dom (incoming i),recover dom w⟫_ℝ else 0

def shifted (dom : Domain (interior A) Γ) (p : ι → Slot) (old moved : ι → Scalar (interior A)) (t : ℝ)
    (w : Scalar (interior A)) :=
  ∑ i, if (p i).stop ≤ t then ⟪recover dom (moved i - old i),recover dom w⟫_ℝ else 0

def testedPrefix (p : ι → Slot) (H₀ : ι → ℝ → H (interior A)) (t : ℝ)
    (z : X (interior A)) :=
  ∑ i, ∫ r in Ioc (0:ℝ) t ∩ times (p i).stop (p i).r, ⟪H₀ i r,testGradient z⟫_ℝ

def Cut.driftPrefix (q : Cut dom T Δ γ h β C p l G B) :=
  testedPrefix p (fun i => signedDrift (q.σ i) q.V q.Z)

def Cut.extraPrefix (q : Cut dom T Δ γ h β C p l G B) :=
  testedPrefix p (fun i r => Flux.residual dom (q.Q i r) (q.Z r) (q.Y r))

theorem Cut.extra_bound {N : ℝ} (c : q.Control D) (hd : 0 ≤ D)
    (hw : Weights h N N p q.S) (t : ℝ) (z : X (interior A)) :
    |q.extraPrefix t z| ≤ D*(N*(3*N))*√√(N*h)*‖testGradient z‖ := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (sum_residual hw hd c) (norm_nonneg _))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  have he := (c i).first.norm.mul_const ‖testGradient z‖
  have hm := inter_subset_right (s := Ioc (0:ℝ) t) (t := times (p i).stop (p i).r)
  rw [← Real.norm_eq_abs,← integral_mul_const]
  refine le_trans ?_ (setIntegral_mono_set he
    (Eventually.of_forall fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (Eventually.of_forall fun r => (fun hx : r ∈ Ioc (0:ℝ) t ∩ times (p i).stop (p i).r => hm hx)))
  exact norm_integral_le_of_norm_le (IntegrableOn.mono_set he hm)
    (Eventually.of_forall fun _ => norm_inner_le_norm _ _)

theorem testedPrefix_add {P R : ι → ℝ → H (interior A)}
    (hp : ∀ i, IntegrableOn (P i) (times (p i).stop (p i).r))
    (hr : ∀ i, IntegrableOn (R i) (times (p i).stop (p i).r))
    (t : ℝ) (z : X (interior A)) :
    testedPrefix p (fun i => P i + R i) t z = testedPrefix p P t z + testedPrefix p R t z := by
  unfold testedPrefix
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hm : Ioc (0:ℝ) t ∩ times (p i).stop (p i).r ⊆ times (p i).stop (p i).r :=
    inter_subset_right
  simp only [Pi.add_apply,inner_add_left]
  exact integral_add (((hp i).mono_set hm).inner_const (testGradient z))
    (((hr i).mono_set hm).inner_const (testGradient z))

theorem Cut.prefix (c : q.Control D) (t : ℝ) (z : X (interior A)) :
    testedPrefix p q.R t z = q.driftPrefix t z + q.extraPrefix t z := by
  refine testedPrefix_add ?_ (fun i => (c i).first) t z
  intro i
  let J := signedDrift (q.σ i) q.V q.Z
  let R := fun r => Flux.residual dom (q.Q i r) (q.Z r) (q.Y r)
  have := finite_duration (p i).stop (p i).r
  have hsum := ((Cut.square c i).integrable (by norm_num)).sub (c i).first
  change IntegrableOn ((J+R)-R) _ at hsum
  rwa [add_sub_cancel_right] at hsum

theorem split_jump (dom : Domain (interior A) Γ) (p : ι → Slot)
    (old moved incoming : ι → Scalar (interior A)) (t : ℝ) (w : Scalar (interior A)) :
    (∑ i, if (p i).stop ≤ t then jumpPair dom old moved incoming w i else 0) =
      fresh dom p incoming t w + shifted dom p old moved t w := by
  unfold fresh shifted
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs
  · rw [jumpPair,map_add,map_sub,inner_sub_left,inner_add_left,inner_sub_left]
    abel
  simp

private theorem parts (a b : ι → ℝ) :
    ∑ i, (-a i + b i) = -∑ i, a i + ∑ i, b i := by
  rw [Finset.sum_add_distrib, Finset.sum_neg_distrib]

private theorem sum_identity {a b u v x y : ℝ} (ha : a = x+y) (hb : b = u+v) :
    -a + b = u + v - x - y := by rw [ha,hb]; abel

theorem Cut.impulse (c : q.Control D) (hd : C ≤ D) (hs : D*h ≤ 1)
    (t : ℝ) (z : X (interior A)) :
    (Cut.grid c hd hs).impulse t z =
      fresh dom p q.incoming t (curl (interior A) z) + shifted dom p q.old q.moved t (curl (interior A) z) -
        q.driftPrefix t z - q.extraPrefix t z := by
  have he := parts (fun i => ∫ r in Ioc (0:ℝ) t ∩ times (p i).stop (p i).r,
      ⟪q.R i r,testGradient z⟫_ℝ) (fun i => if (p i).stop ≤ t then
      jumpPair dom q.old q.moved q.incoming (curl (interior A) z) i else 0)
  exact he.trans (sum_identity (Cut.prefix c t z)
    (split_jump dom p q.old q.moved q.incoming t (curl (interior A) z)))

end SingleControl.Calibration
