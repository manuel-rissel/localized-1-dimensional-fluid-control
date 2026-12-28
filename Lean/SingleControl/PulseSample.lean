module

public import SingleControl.PulseLifted
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sampling vorticity on a slot from its preceding gap

The estimate uses the weak lifted equation and integrates over all
starting times in the gap. Both the short duration of the whole interval
and the small square integral of the extra flux enter the absorption.
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Cartesian.SlotEnergy
open Set Real Filter Topology MeasureTheory
open LocalizedBoundary LocalizedBoundary.Spatial

variable {Ω : Set Plane} {T B c g s t a h : ℝ} {z U : ℝ → Scalar Ω}
  {G A F J : ℝ → H Ω} {d : ℝ → ℝ}

/-- The value a is one plus the largest L² norm on the slot. -/
def Peak (z : ℝ → Scalar Ω) (g T a : ℝ) :=
  ∃ t ∈ Icc g T, a = 1+‖z t‖ ∧ ∀ r ∈ Icc g T, 1+‖z r‖ ≤ a

lemma Peak.one_le (hp : Peak z g T a) : 1 ≤ a := by
  obtain ⟨t,_,rfl,_⟩ := hp
  exact le_add_of_nonneg_right (norm_nonneg _)

lemma Peak.upper (hp : Peak z g T a) {r : ℝ} (hr : r ∈ Icc g T) : ‖z r‖ ≤ a-1 := by
  obtain ⟨t,_,_,he⟩ := hp
  linarith [he r hr]

namespace Lifted
variable (q : Lifted T B z U G A F J d)
include q

lemma peak (hg : g ∈ Icc 0 T) : ∃ a : ℝ, Peak z g T a := by
  obtain ⟨t,ht,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hg.2)
    (q.old.norm.mono (Icc_subset_Icc_left hg.1))
  exact ⟨_,t,ht,rfl,fun r hr => add_le_add_right (hm hr) _⟩

lemma sample_point (hg : g ∈ Icc 0 T) (hp : Peak z g T a)
    (hT : B*T ≤ 1/16) (hj : (∫ r in Icc 0 T, ‖J r‖^2) ≤ a^2/32)
    (hs : s ∈ Icc 0 g) :
    a^2 ≤ 36*(1+B)^2 + 8*‖z s‖^2 := by
  have hs' : s ∈ Icc 0 T := Icc_subset_Icc_right hg.2 hs
  obtain ⟨v,hv,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hs'.2)
    (q.cont.norm.mono (Icc_subset_Icc_left hs'.1))
  have he := q.increase hs' hv (fun _ hr => hm hr)
  obtain ⟨r,hr,rfl,_⟩ := hp
  have hB := q.nonneg
  have hr' : ‖z r‖ ≤ B+‖U v‖ := (norm_le_norm_sub_add _ (U r)).trans
    (add_le_add (q.lift r (Icc_subset_Icc_left hg.1 hr)) (hm (Icc_subset_Icc_left hs.2 hr)))
  have hs₀ : ‖U s‖ ≤ B+‖z s‖ := (norm_le_norm_sub_add _ (z s)).trans
    (add_le_add (by rw [norm_sub_rev]; exact q.lift s hs') le_rfl)
  have h₁ : ‖U s‖^2 ≤ 2*B^2+2*‖z s‖^2 :=
    (pow_le_pow_left₀ (norm_nonneg _) hs₀ 2).trans (by nlinarith [sq_nonneg (B-‖z s‖)])
  have h₂ : (1+‖z r‖)^2 ≤ 2*(1+B)^2+2*‖U v‖^2 :=
    (pow_le_pow_left₀ (by positivity : 0 ≤ 1+‖z r‖)
      (show 1+‖z r‖ ≤ 1+B+‖U v‖ by linarith) 2).trans
      (by nlinarith [sq_nonneg (1+B-‖U v‖)])
  have h₃ := mul_le_mul_of_nonneg_right hT (sq_nonneg ‖U v‖)
  linarith [sq_nonneg (‖U v‖-4*B),sq_nonneg B]

theorem sample (hg : g ∈ Icc 0 T) (hp : Peak z g T a)
    (hT : B*T ≤ 1/16) (hj : (∫ r in Icc 0 T, ‖J r‖^2) ≤ a^2/32)
    (hc : 0 ≤ c) (hh : h ≤ c*g) (hgt : g ≤ h) :
    h*a^2 ≤ c*(36*(1+B)^2+8)*(h + ∫ r in Icc 0 g, ‖z r‖^2) := by
  have hi : IntegrableOn (fun r => ‖z r‖^2) (Icc 0 g) :=
    ((q.old.norm.pow 2).mono (Icc_subset_Icc_right hg.2)).integrableOn_compact isCompact_Icc
  have hm := setIntegral_mono_on
    (integrableOn_const (C := a^2) isCompact_Icc.measure_lt_top.ne)
    ((integrableOn_const (C := 36*(1+B)^2) isCompact_Icc.measure_lt_top.ne).add (hi.const_mul 8))
    measurableSet_Icc (fun r hr => q.sample_point hg hp hT hj hr)
  change (∫ _ : ℝ in Icc 0 g, a^2) ≤
    ∫ r in Icc 0 g, 36*(1+B)^2 + 8*‖z r‖^2 at hm
  have hi' : IntegrableOn (fun _ => 36*(1+B)^2) (Icc (0 : ℝ) g) :=
    integrableOn_const isCompact_Icc.measure_lt_top.ne
  rw [integral_add hi' (hi.const_mul 8),
    integral_const_mul,integral_const_mul,setIntegral_const,setIntegral_const,volume_real_Icc,sub_zero,
    max_eq_left hg.1,smul_eq_mul,smul_eq_mul] at hm
  rw [show c*(36*(1+B)^2+8)*(h + ∫ r in Icc 0 g, ‖z r‖^2) =
    c*((36*(1+B)^2+8)*(h + ∫ r in Icc 0 g, ‖z r‖^2)) by ring]
  refine (mul_le_mul_of_nonneg_right hh (sq_nonneg a)).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hc
  have hn : 0 ≤ ∫ r in Icc 0 g, ‖z r‖^2 := integral_nonneg (fun _ => sq_nonneg _)
  linarith [hg.1,mul_nonneg (sq_nonneg (1+B)) hn,
    mul_le_mul_of_nonneg_right hgt (sq_nonneg (1+B))]

end Lifted
end SingleControl.Pulse.Cartesian.SlotEnergy
