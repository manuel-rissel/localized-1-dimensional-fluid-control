module

public import SingleControl.PulseEnergy
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Physical packet bounds during a slot

The square of the spatial fourth norm is integrated over a time window
of length ρ². The resulting mixed norm has order ρ^(1/4).
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Cartesian
open Set Real Filter Topology MeasureTheory Cylinder
open LocalizedBoundary.Spatial (Plane)

variable {L δ ρ K C M e : ℝ} {A E : Set Plane} {u : Flow} {f : Frame L}
  {Y : Plane → Plane} {a b : ℝ → ℝ}

def fourthSq (A : Set Plane) (u : Flow) (t : ℝ) : ℝ :=
  √(∫ x in interior A, |u t x|^4)

theorem fourthSq_continuous (ha : IsCompact A) {I : Set ℝ} (hi : IsCompact I)
    (hu : ContinuousOn (Function.uncurry u) (I ×ˢ A)) : ContinuousOn (fourthSq A u) I := by
  obtain ⟨D,hD⟩ := (hi.prod ha).exists_bound_of_continuousOn (hu.abs.pow 4)
  have hd : IntegrableOn (fun _ => D) (interior A) :=
    integrableOn_const (lt_of_le_of_lt (measure_mono interior_subset) ha.measure_lt_top).ne
  unfold fourthSq
  refine (continuousOn_of_dominated (F := fun t x => |u t x|^4) ?_ ?_ hd ?_).sqrt
  · intro t ht
    exact (((hu.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hx => ⟨ht,interior_subset hx⟩)).abs.pow 4)).aestronglyMeasurable
        isOpen_interior.measurableSet
  · intro t ht
    filter_upwards [ae_restrict_mem isOpen_interior.measurableSet] with x hx
    exact hD (t,x) ⟨ht,interior_subset hx⟩
  · filter_upwards [ae_restrict_mem isOpen_interior.measurableSet] with x hx
    exact ((hu.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun _ ht => ⟨ht,interior_subset hx⟩)).abs.pow 4)

theorem fourth_time (hρ : 0 < ρ) (hK : 0 ≤ K) (hM : 0 ≤ M)
    (h : ∀ t ∈ Icc (e-ρ^2) e, (∫ x in interior A, |u t x|^4) ≤ (K/ρ)^3*M) :
    √(∫ t in Icc (e-ρ^2) e, fourthSq A u t) ≤ √√(K^3*M) * √√ρ := by
  have ht : volume (Icc (e-ρ^2) e) < ⊤ := isCompact_Icc.measure_lt_top
  have he := norm_setIntegral_le_of_norm_le_const ht (C := √((K/ρ)^3*M))
    (f := fourthSq A u) (fun t ht => by
      rw [Real.norm_eq_abs,fourthSq,abs_of_nonneg (sqrt_nonneg _)]
      exact sqrt_le_sqrt (h t ht))
  rw [Real.norm_eq_abs,volume_real_Icc,sub_sub_cancel,max_eq_left (sq_nonneg _)] at he
  refine (sqrt_le_sqrt ((le_abs_self _).trans he)).trans_eq ?_
  rw [← sqrt_sq (sq_nonneg ρ),← sqrt_mul (by positivity),
      show (K/ρ)^3*M*(ρ^2)^2 = K^3*M*ρ by field_simp,
      sqrt_mul (by positivity),sqrt_mul (by positivity)]

structure PacketBounds (A : Set Plane) (ρ C e : ℝ) (u : Flow) : Prop where
  mass : ∀ t ∈ Icc (e-ρ^2) e, (∫ x in interior A, |u t x|) ≤ C
  integrable : IntegrableOn (fourthSq A u) (Icc (e-ρ^2) e)
  timeNorm : √(∫ t in Icc (e-ρ^2) e, fourthSq A u t) ≤ C*√√ρ
  energy : ∀ t ∈ Icc (e-ρ^2) e, ∀ ψ : Plane → ℝ, Stream A (u t) ψ → Energy A ρ C ψ

theorem Energy.mono {ψ : Plane → ℝ} (h : Energy A ρ C ψ) (hρ : 0 < ρ) (hc : C ≤ M) :
    Energy A ρ M ψ := by
  have he := mul_le_mul_of_nonneg_right hc hρ.le
  refine ⟨fun x hx => (h.uniform x hx).trans he,
    h.potential.trans (mul_le_mul_of_nonneg_right he (sqrt_nonneg _)),
    h.velocity.trans he,fun φ hφ => (h.mixed φ hφ).trans ?_⟩
  exact mul_le_mul_of_nonneg_right he (integral_nonneg (fun _ => abs_nonneg _))

namespace Tube
variable (T : Tube f A E δ)
include T

/-- Uniform in the end time of the slot and the choice of classical solution. -/
theorem packet_estimates (p : Profiles b a (f.flux Y) L) (hY : ContDiff ℝ (⊤ : ℕ∞) Y) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ ρ : ℝ in 𝓝[>] 0, ∀ e : ℝ, ∀ u : Flow,
      ClassicalFlow A Y b e ρ u → BoundaryData f u a b e ρ → PacketBounds A ρ C e u := by
  obtain ⟨K,hK,hk⟩ := T.envelopes p hY
  obtain ⟨M,hM,hm⟩ := T.mass_bound K hK
  obtain ⟨B,hB,hb⟩ := T.energy_bound K hK
  let C := max M (max (√√(K^3*M)) B)
  refine ⟨C,hM.trans (le_max_left _ _),?_⟩
  filter_upwards [hb,Ioo_mem_nhdsGT T.depth] with ρ he hρ
  intro e u hu hw
  have hp := hk ρ hρ e u hu hw
  have h (t : ℝ) (ht : t ∈ Icc (e-ρ^2) e) := hm ρ hρ (u t) (hp t ht)
  refine ⟨fun t ht => (h t ht).1.trans (le_max_left _ _),
    (fourthSq_continuous T.compact isCompact_Icc hu.cont).integrableOn_compact isCompact_Icc,
    (fourth_time hρ.1 hK hM (fun t ht => (h t ht).2)).trans ?_,?_⟩
  · exact mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_right _ _)) (sqrt_nonneg _)
  · intro t ht ψ hs
    exact (he _ _ (hp t ht) hs).mono hρ.1 ((le_max_right _ _).trans (le_max_right _ _))

end Tube
end SingleControl.Pulse.Cartesian
