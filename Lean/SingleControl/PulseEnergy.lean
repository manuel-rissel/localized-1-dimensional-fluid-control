module

public import SingleControl.PulseMass
public import SingleControl.PulsePoisson
public import SingleControl.PulseGreen
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Energy of a passive packet

For the rotated gradient of a stream function, the squared Euclidean
velocity is exactly the self-pairing of the two Cartesian derivatives.
Green's identity gives both the energy and the mixed energy estimate.
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Cartesian
open Set Real Filter Topology MeasureTheory Cylinder
open LocalizedBoundary.Spatial (Plane)

variable {L δ ρ K C : ℝ} {A E : Set Plane} {ψ φ p : Plane → ℝ} {f : Frame L}

structure Stream (A : Set Plane) (p ψ : Plane → ℝ) : Prop where
  regular : ContDiff ℝ 2 ψ
  zero : ∀ x ∈ frontier A, ψ x = 0
  source : ∀ x ∈ interior A, laplace ψ x = p x

structure Energy (A : Set Plane) (ρ C : ℝ) (ψ : Plane → ℝ) : Prop where
  uniform : ∀ x ∈ A, |ψ x| ≤ C*ρ
  potential : √(∫ x in interior A, ψ x ^ 2) ≤ C*ρ*√(volume.real (interior A))
  velocity : (∫ x in interior A, gradPair ψ ψ x) ≤ C*ρ
  mixed : ∀ φ : Plane → ℝ, ContDiff ℝ 2 φ →
    |∫ x in interior A, gradPair ψ φ x| ≤ C*ρ*(∫ x in interior A, |laplace φ x|)

lemma Stream.twice (h : Stream A p ψ) : Twice A ψ :=
  ⟨h.regular.continuous.continuousOn,fun x _ => h.regular.differentiable (by norm_num) x,
    fun x _ => (h.regular.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x⟩

theorem laplace_continuous (h : ContDiff ℝ 2 φ) : Continuous (laplace φ) := by
  have hc (w : Plane) : Continuous (fun x => Hess φ x w w) :=
    (((h.fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero).clm_apply
      continuous_const).clm_apply continuous_const
  exact (hc (1,0)).add (hc (0,1))

theorem mixed_bound (ha : IsCompact A) (hψ : ContDiff ℝ 2 ψ) (hz : ∀ x ∈ frontier A, ψ x = 0)
    (hφ : ContDiff ℝ 2 φ) (hb : ∀ x ∈ A, |ψ x| ≤ C) :
    |∫ x in interior A, gradPair ψ φ x| ≤ C*(∫ x in interior A, |laplace φ x|) := by
  rw [green ha hψ hφ hz,abs_neg,← Real.norm_eq_abs,← integral_const_mul]
  refine norm_integral_le_of_norm_le ((interior_integrable ha (laplace_continuous hφ).abs).const_mul C) ?_
  filter_upwards [ae_restrict_mem isOpen_interior.measurableSet] with x hx
  rw [Real.norm_eq_abs,abs_mul]
  exact mul_le_mul_of_nonneg_right (hb x (interior_subset hx)) (abs_nonneg _)

theorem potential_bound (ha : IsCompact A) (hC : 0 ≤ C) (hb : ∀ x ∈ A, |ψ x| ≤ C) :
    √(∫ x in interior A, ψ x ^ 2) ≤ C*√(volume.real (interior A)) := by
  have he := norm_setIntegral_le_of_norm_le_const (μ := volume)
    (f := fun x => ψ x ^ 2) (C := C ^ 2)
    (lt_of_le_of_lt (measure_mono (interior_subset (s := A))) ha.measure_lt_top)
    (fun x hx => by
      rw [norm_pow,Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hb x (interior_subset hx)) _)
  rw [Real.norm_eq_abs] at he
  refine (sqrt_le_sqrt ((le_abs_self _).trans he)).trans_eq ?_
  rw [sqrt_mul (sq_nonneg _),sqrt_sq hC]

namespace Tube
variable (T : Tube f A E δ)
include T

/-- Static estimates for every packet fitting the exponential collar bound. -/
theorem energy_bound (K : ℝ) (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ ρ : ℝ in 𝓝[>] 0, ∀ p ψ : Plane → ℝ,
      Envelope f A E δ ρ K p → Stream A p ψ → Energy A ρ C ψ := by
  obtain ⟨B,hB,hb⟩ := T.potential K hK
  obtain ⟨M,hM,hm⟩ := T.mass_bound K hK
  refine ⟨B+B*M,by positivity,?_⟩
  filter_upwards [hb,Ioo_mem_nhdsGT T.depth] with ρ h hρ
  intro p ψ hp hs
  have hr := hp.pos
  have he := h p ψ hp hs.twice hs.zero (fun x hx => by rw [hs.source x hx])
  have hb' : ∀ x ∈ A, |ψ x| ≤ (B+B*M)*ρ := fun x hx =>
    (he x hx).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hr.le)
  refine ⟨hb',potential_bound T.compact (by positivity) hb',?_,
    fun φ hφ => mixed_bound T.compact hs.regular hs.zero hφ hb'⟩
  have hm' : (∫ x in interior A, |laplace ψ x|) ≤ M := by
    refine le_trans (le_of_eq ?_) (hm ρ hρ p hp).1
    exact setIntegral_congr_fun isOpen_interior.measurableSet (fun x hx => by rw [hs.source x hx])
  refine (le_abs_self _).trans ((mixed_bound T.compact hs.regular hs.zero hs.regular he).trans
    ((mul_le_mul_of_nonneg_left hm' (by positivity)).trans ?_))
  rw [add_mul,mul_right_comm B ρ M]
  exact le_add_of_nonneg_left (by positivity)

end Tube
end SingleControl.Pulse.Cartesian
