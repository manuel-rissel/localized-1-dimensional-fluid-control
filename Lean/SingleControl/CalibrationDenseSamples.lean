module
public import SingleControl.CalibrationWeakIntegral
public import SingleControl.CalibrationSignedLipschitz
public import SingleControl.MeshPriorValues
public import SingleControl.CalibrationSlotVariation
public import SingleControl.PulseResidualLimit
public import SingleControl.CalibrationSignedBounds
public import SingleControl.CalibrationRemainder
public import SingleControl.PulseFixedAux
public import SingleControl.MeshRate
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Sampling estimates on the dense range of the Dirichlet inverse -/

@[expose] public noncomputable section
namespace SingleControl.Calibration
open Set Real Filter Topology MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse SingleControl.Pulse.Cartesian SingleControl.Cone.Rough
open scoped InnerProductSpace
set_option maxHeartbeats 1000000

open SingleControl.Pulse.Cartesian.Flux
variable {Γ A : Set Plane} {ι : Type*} [Fintype ι] {p : ι → Slot}
  {T K h γ β C Δ : ℝ}

variable {dom : Domain (interior A) Γ} {l : VelocityInterpolation (interior A) K}
  {G : Load (interior A) T} {B : Cone.Rough.V (interior A) T →L[ℝ] Load (interior A) T}
variable {D : ℝ} {q : Cut dom T Δ γ h β C p l G B}
  {v : Cone.Rough.V (interior A) T}
variable {a b t μ : ℝ} {w : Cone.Rough.V (interior A) T} {M N : Scalar (interior A) →L[ℝ] H (interior A)}

variable {n : ℕ} {p : Fin n → Slot} {q : Cut dom T Δ γ h β C p l G B}
  {R L : ℝ}

def Cut.test (q : Cut dom T Δ γ h β C p l G B) (w : Scalar (interior A)) (r : ℝ) :=
  -⟪without dom p q.Q q.U r,recover dom w⟫_ℝ

theorem Cut.test_ae (q : Cut dom T Δ γ h β C p l G B) (w : Scalar (interior A)) :
    q.test w =ᵐ[time T] fun r => ⟪q.Z r,potentialMap dom w⟫_ℝ := by
  filter_upwards [q.graph.choose_spec.2.1,Cut.rep q.graph.choose_spec.1] with r h₁ h₂
  rw [Cut.test,← h₁,h₂,real_inner_comm (potentialMap dom w),potential_pairing,real_inner_comm]

theorem Cut.test_left (hp : Mesh.PriorValues q) (w : Scalar (interior A)) (i : Fin n) (t : ℝ) :
    Tendsto (cut t (q.test w)) (𝓝[<] (p i).stop)
      (𝓝 (if (p i).stop ≤ t then ⟪q.old i,potentialMap dom w⟫_ℝ else 0)) := by
  apply cut_left
  rw [real_inner_comm,potential_pairing,real_inner_comm]
  exact (hp.limits i w).neg

theorem Cut.test_integrable (q : Cut dom T Δ γ h β C p l G B) (w : Scalar (interior A)) :
    IntegrableOn (q.test w) (Icc 0 T) := by
  have hh : IntegrableOn (fun r => ⟪q.Z r,potentialMap dom w⟫_ℝ) (Icc 0 T) :=
    ((((curl (interior A)).comp_memLp' (Lp.memLp q.jet)).ae_eq q.graph.choose_spec.1).integrable
      (by norm_num)).inner_const _
  exact hh.congr (q.test_ae w).symm

theorem Cut.test_integral (q : Cut dom T Δ γ h β C p l G B) (w : Scalar (interior A))
    (ha : 0 ≤ a) (hb : b ≤ T) (t : ℝ) :
    (∫ r in Ioc a b, cut t (q.test w) r) = integrated a b t q.jet (potentialMap dom w) := by
  rw [cut,setIntegral_indicator measurableSet_Iic]
  have hs : Ioc a b ∩ Iic t ⊆ Icc 0 T :=
    inter_subset_left.trans (Ioc_subset_Icc_self.trans (Icc_subset_Icc ha hb))
  refine integral_congr_ae (ae_restrict_of_ae_restrict_of_subset hs ?_)
  filter_upwards [q.test_ae w,q.graph.choose_spec.1] with r he hz
  exact he.trans (congrArg (fun x => ⟪x,potentialMap dom w⟫_ℝ) hz.symm)

theorem Cut.test_slot (q : Cut dom T Δ γ h β C p l G B) (w : Scalar (interior A)) (t : ℝ) :
    signedSamples p q.σ q.Z t (potentialMap dom w) =
      ∑ i, ∫ r in times (p i).stop (p i).r, q.σ i r * cut t (q.test w) r := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← cut_integral (q.packed.afterZero i)]
  have hs := inter_subset_right (s := Ioc (0:ℝ) t) |>.trans (slot_in_time q.packed i)
  refine integral_congr_ae (ae_restrict_of_ae_restrict_of_subset hs ?_)
  exact (q.test_ae w).mono fun r hr => congrArg (q.σ i r * ·) hr.symm

theorem Cut.test_cost {D : ℝ} {c : q.Control D} {hd : C ≤ D} {hs : D*h ≤ 1}
    (hc : (Cut.grid c hd hs).Controlled L R) (w : Scalar (interior A)) (ht : t ∈ Icc 0 T) :
    Variation T (Grid.cost dom D R w + L*‖recover dom w‖) (cut t (q.test w)) := by
  refine (hc.variation w).neg.cutoff (ht.1.trans ht.2) ht.1 ?_
  intro r hr
  rw [abs_neg]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
    (hc.energy r hr) (norm_nonneg _))

theorem Cut.quadrature {D : ℝ} {c : q.Control D} {hd : C ≤ D} {hs : D*h ≤ 1}
    (hc : (Cut.grid c hd hs).Controlled L R) (hp : Mesh.PriorValues q)
    (ha : 0 ≤ a) (hb : b ≤ T) (hn : a + n*h = b)
    (he : ∀ i, (p i).stop ∈ Ioc (a+h*i.val) (a+h*i.val+h))
    (w : Scalar (interior A)) (ht : t ∈ Icc 0 T) :
    |weighted p q.old h t (potentialMap dom w) - integrated a b t q.jet (potentialMap dom w)| ≤
      h * (Grid.cost dom D R w + L*‖recover dom w‖) := by
  rw [← q.test_integral w ha hb]
  exact variation_quadrature ha hb q.schedule.step hn he (Cut.test_cost hc w ht)
    ((q.test_integrable w).indicator measurableSet_Iic) (fun i => Cut.test_left hp w i t)

theorem Cut.signed_error {D : ℝ} {c : q.Control D} {hd : C ≤ D} {hs : D*h ≤ 1}
    (hc : (Cut.grid c hd hs).Controlled L R) (hp : Mesh.PriorValues q)
    (hm : ∀ i, (∫ r in times (p i).stop (p i).r, q.σ i r) = μ*h)
    (w : Scalar (interior A)) (ht : t ∈ Icc 0 T) :
    |μ * weighted p q.old h t (potentialMap dom w) -
      signedSamples p q.σ q.Z t (potentialMap dom w)| ≤
      C*h * (Grid.cost dom D R w + L*‖recover dom w‖) := by
  rw [q.test_slot]
  exact slot_variation_error q.packed (ht.1.trans ht.2) (Cut.test_cost hc w ht)
    ((q.test_integrable w).indicator measurableSet_Iic) (fun i => Cut.test_left hp w i t)
    q.signal q.schedule.step q.nn hm q.budget

end SingleControl.Calibration
