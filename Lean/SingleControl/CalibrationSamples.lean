module
public import SingleControl.CalibrationSignedSample
public import SingleControl.PulseResidualLimit
public import SingleControl.CalibrationSignedBounds
public import SingleControl.CalibrationRemainder
public import SingleControl.PulseFixedAux
public import SingleControl.MeshRate
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Combining the four prefix limits -/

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
variable {I : ℕ → Type} [∀ n, Fintype (I n)] {p : ∀ n, I n → Slot}
  {Δ h : ℕ → ℝ} {F : ℕ → Load (interior A) T} {D' : ℕ → Cone.Rough.V (interior A) T →L[ℝ] Load (interior A) T}
  {L δ : ℝ} {E : Set Plane} {f : Frame L} {V : Plane → Plane}
  (g : ∀ n, Cut dom T (Δ n) γ (h n) β C (p n) l (F n) (D' n))

def Sampling (a b μ : ℝ) : Prop :=
  ∀ φ : ℕ → ℕ, Tendsto φ atTop atTop → ∀ w : Cone.Rough.V (interior A) T,
    WeakGraph ((fun n => (g n).jet) ∘ φ) w → ∀ t ∈ Icc 0 T, ∀ d : Scalar (interior A),
    Tendsto (fun n => weighted (p (φ n)) (g (φ n)).old (h (φ n)) t d) atTop
      (𝓝 (integrated a b t w d)) ∧
    Tendsto (fun n => signedSamples (p (φ n)) (g (φ n)).σ (g (φ n)).Z t d) atTop
      (𝓝 (μ * integrated a b t w d))

def Receiving (G : Load (interior A) T) : Prop :=
  ∀ t ∈ Icc 0 T, ∀ z : X (interior A), Tendsto
    (fun n => fresh dom (p n) (g n).incoming t (curl (interior A) z)) atTop
    (𝓝 (∫ r in (0:ℝ)..t, G r z))

theorem extra_limit {R : ℝ} (hh : Tendsto h atTop (𝓝 0)) (hd : C ≤ D)
    (hc : ∀ n, (g n).Control D)
    (hw : ∀ n, Weights (h n) R R (p n) (g n).S) (t : ℝ) (z : X (interior A)) :
    Tendsto (fun n => (g n).extraPrefix t z) atTop (𝓝 0) := by
  have hs : Tendsto (fun n => D*(R*(3*R))*√√(R*h n)*‖testGradient z‖) atTop (𝓝 0) :=
    by simpa using ((((hh.const_mul R).sqrt).sqrt).const_mul (D*(R*(3*R)))).mul_const ‖testGradient z‖
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hs
  rw [sub_zero,Real.norm_eq_abs]
  exact Cut.extra_bound (hc n) ((g n).nn.trans hd) (hw n) t z

theorem sum_prefix {F G : Load (interior A) T} (ht : t ∈ Icc 0 T) (z : X (interior A)) :
    (∫ r in (0:ℝ)..t, (F+G) r z) =
      (∫ r in (0:ℝ)..t, F r z) + ∫ r in (0:ℝ)..t, G r z := by
  have hm : volume.restrict (Ioc (0:ℝ) t) ≤ time T :=
    Measure.restrict_mono_set _ (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2))
  have hi (E : Load (interior A) T) := ((eval_memLp z (Lp.memLp E)).mono_measure hm).integrable (by norm_num)
  simp only [intervalIntegral.integral_of_le ht.1]
  rw [← integral_add (hi F) (hi G)]
  refine integral_congr_ae ?_
  filter_upwards [(Lp.coeFn_add F G).filter_mono (ae_mono hm)] with r hr
  rw [hr,Pi.add_apply,add_apply]

end SingleControl.Calibration
