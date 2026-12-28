module

public import SingleControl.PulseMetric
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Velocity and potential bounds after moving a packet

Each nonzero value of the new packet comes from within a fixed multiple
of the old radius. This property survives zero extension and suffices
for the norm estimates. The moved packet need only be measurable and
square integrable.
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Cartesian
open Set Real Filter Topology MeasureTheory Cylinder
open LocalizedBoundary LocalizedBoundary.Spatial

variable {L δ ρ K B C M : ℝ} {A E Ω Γ : Set Plane} {f : Frame L} {p : Plane → ℝ}

def Relocated (A : Set Plane) (p : Plane → ℝ) (D : ℝ) (z : Scalar (interior A)) :=
  ∀ᵐ x ∂volume.restrict (interior A), z x = 0 ∨
    ∃ y ∈ interior A, dist x y ≤ D ∧ z x = p y

lemma Relocated.self (ha : IsCompact A) (hp : ContinuousOn p A) :
    Relocated A p 0 (scalar ha hp) := by
  filter_upwards [scalar_ae ha hp,ae_restrict_mem isOpen_interior.measurableSet] with x hx hi
  exact Or.inr ⟨x,hi,(dist_self _).le,hx⟩

lemma Relocated.zero_extension (U : Set Plane) (g : Plane → Plane)
    (hg : MapsTo g U (interior A)) {z : Scalar (interior A)}
    (hz : ⇑z =ᵐ[volume.restrict (interior A)] U.indicator (p ∘ g))
    (hd : ∀ x ∈ U, dist x (g x) ≤ M) : Relocated A p M z := by
  filter_upwards [hz] with x hx
  by_cases h : x ∈ U
  · rw [hx,indicator_of_mem h]
    exact Or.inr ⟨_,hg h,hd _ h,rfl⟩
  · exact Or.inl (hx.trans (indicator_of_notMem h _))

def metricMajorant (A : Set Plane) (δ ρ K : ℝ) (x : Plane) :=
  K*exp (-(wallDist A δ x / ρ))/ρ

lemma Envelope.relocated {z : Scalar (interior A)} (hp : Envelope f A E δ ρ K p)
    (T : Tube f A E δ) (hz : Relocated A p (M*ρ) z) :
    ∀ᵐ x ∂volume.restrict (interior A), |z x| ≤ |metricMajorant A δ ρ (K*exp M) x| := by
  filter_upwards [hz] with x hx
  rcases hx with hh | ⟨y,hy,hd,hv⟩
  · rw [hh,abs_zero]
    exact abs_nonneg _
  rw [hv]
  refine (hp.wall_bound T hy).trans (le_trans ?_ (le_abs_self _))
  have hr := hp.pos
  have h : -(wallDist A δ y / ρ) ≤ M + -(wallDist A δ x / ρ) := by
    field_simp
    linarith [wallDist_shift A δ x y]
  unfold metricMajorant
  rw [mul_assoc,← exp_add]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr h) hp.nn) hr.le

lemma PhysicalBounds.rescale {dom : Domain Ω Γ} {z : Scalar Ω}
    (h : PhysicalBounds dom (B*ρ) C z) (hρ : 0 < ρ) (hB : 1 ≤ B) :
    PhysicalBounds dom ρ (C*B) z := by
  have hc := h.nn
  refine ⟨hρ,by have := zero_lt_one.trans_le hB; positivity,?_,?_,?_,
    h.speed.mono (fun _ hx => hx.trans (le_mul_of_one_le_right hc hB))⟩
  · rw [mul_assoc]; exact h.kinetic
  · rw [mul_assoc C B ρ]; exact h.potential
  · rw [mul_assoc]; exact h.uniform

namespace Tube
variable (T : Tube f A E δ)
include T

theorem metric_majorants :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ K : ℝ, 0 ≤ K → ∀ ρ : ℝ, 0 < ρ →
    Envelope f A E δ (B*ρ) (B*K) (metricMajorant A δ ρ K) := by
  obtain ⟨B,hB,hc,he⟩ := T.wallDist_lower
  have hb := zero_lt_one.trans_le hB
  refine ⟨B,hB,fun K hk ρ hρ => ?_⟩
  have h (x : Plane) (d : ℝ) (hd : d ≤ B * wallDist A δ x) :
      |metricMajorant A δ ρ K x| ≤ B*K * exp (-(d/(B*ρ))) / (B*ρ) := by
    unfold metricMajorant
    rw [abs_of_nonneg (by positivity)]
    have hv : -(wallDist A δ x/ρ) ≤ -(d/(B*ρ)) := by
      field_simp
      linarith
    refine (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hv) hk) hρ.le).trans_eq ?_
    field_simp
  refine ⟨by positivity,by positivity,?_,fun s d hd => h _ _ (hc _ _ hd),
    fun x hx => h _ _ (he _ hx)⟩
  exact ((continuous_const.mul (Real.continuous_exp.comp ((wallDist_continuous A δ).div_const ρ).neg)).div_const
    ρ).continuousOn

theorem moved_bounds (dom : Domain (interior A) Γ) (K M : ℝ) (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ ρ : ℝ in 𝓝[>] 0, ∀ p : Plane → ℝ,
    Envelope f A E δ ρ K p → ∀ z : Scalar (interior A),
      Relocated A p (M*ρ) z → PhysicalBounds dom ρ C z := by
  obtain ⟨B,hB,he⟩ := T.metric_majorants
  have hb := zero_lt_one.trans_le hB
  obtain ⟨C,hC,h⟩ := T.dominated_bounds dom (B*(K*exp M)) (by positivity)
  have ht : Tendsto (fun ρ => B*ρ) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using ((tendsto_id (x := 𝓝 (0:ℝ))).const_mul B).mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))
    · filter_upwards [self_mem_nhdsWithin] with ρ hρ using mul_pos hb hρ
  refine ⟨C*B,by positivity,?_⟩
  filter_upwards [ht.eventually h] with ρ hh
  intro p hp z hz
  exact (hh _ (he _ (by positivity) _ hp.pos) z
    (hp.relocated T hz)).rescale hp.pos hB

end Tube
end SingleControl.Pulse.Cartesian
