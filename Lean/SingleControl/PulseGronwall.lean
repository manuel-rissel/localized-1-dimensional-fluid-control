module

public import SingleControl.PulseYoung
public import Boundary.TransportStability
import Mathlib.Tactic.Positivity

/-!
# Uniform energy control for a train with jumps

The integral majorant is continuous even at an instantaneous jump
of the nondecreasing energy. The bound is independent of the mesh size,
the number of slots, and the indexing of active slots.
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Cartesian.History
open Set Real Filter Topology MeasureTheory
open LocalizedBoundary

variable {T P Q γ B C : ℝ} {E Z : ℝ → ℝ}

theorem jumping_gronwall (hT : 0 ≤ T) (hQ : 0 ≤ Q) (hm : MonotoneOn E (Icc 0 T))
    (he : ∀ t ∈ Icc 0 T, E t ≤ P + Q*(∫ r in Ioc 0 t, E r)) :
    E T ≤ Real.exp (T*Q)*P := by
  let F := fun t => P+Q*(∫ r in (0:ℝ)..t, E r)
  have hb (t) (ht : t ∈ Icc 0 T) : E t ≤ F t := by
    unfold F
    rw [intervalIntegral.integral_of_le ht.1]
    exact he t ht
  have hi : IntegrableOn E (Icc 0 T) := hm.integrableOn_isCompact isCompact_Icc
  have hj := (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hi
  have hc : ContinuousOn F (Icc 0 T) := by
    have hh := (hj.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc).continuousOn
    rw [uIcc_of_le hT] at hh
    exact continuousOn_const.add (continuousOn_const.mul hh)
  have hq : IntegrableOn (fun _ => Q) (Icc (0:ℝ) T) :=
    integrableOn_const isCompact_Icc.measure_lt_top.ne
  refine (hb _ (right_mem_Icc.mpr hT)).trans ((gronwall_majorant (c := P) hc hq
    (Eventually.of_forall (fun _ => hQ)) ?_ T (right_mem_Icc.mpr hT)).trans_eq ?_)
  · intro t ht
    change P+Q*(∫ r in (0:ℝ)..t, E r) ≤ _
    rw [intervalIntegral.integral_const_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (intervalIntegral.integral_mono_on ht.1
        ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
          (hi.mono_set (Icc_subset_Icc_right ht.2)))
        ((hc.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)
        (fun _ hr => hb _ (Icc_subset_Icc_right ht.2 hr))) hQ)
  · rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul]

/-- This step requires the kinetic inequality from the velocity equation.
It handles the time summation and the absorption at the last active slot. -/
theorem uniform_energy (hT : 0 ≤ T) (hγ : 0 < γ) (hB : 0 ≤ B) (hC : 0 ≤ C) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ h : ℝ in 𝓝[>] 0,
      ∀ (ι : Type) (E Z : ℝ → ℝ), MonotoneOn E (Icc 0 T) →
      (∀ t ∈ Icc 0 T, 0 ≤ E t) → IntegrableOn Z (Ioc 0 T) →
      (∀ t ∈ Ioc 0 T, 0 ≤ Z t) →
      (∀ t ∈ Icc 0 T, (∫ r in Ioc 0 t, Z r) ≤ E t) →
      (∀ t ∈ Icc 0 T, EnergyInequality ι γ h B C E Z t) →
      ∀ t ∈ Icc 0 T, E t ≤ K := by
  obtain ⟨P,Q,hP,hQ,ha⟩ := absorb hT hγ hB hC
  refine ⟨Real.exp (T*Q)*P,by positivity,?_⟩
  filter_upwards [ha] with h hh
  intro ι E Z hm hn hi hz he hv t ht
  refine (hm ht (right_mem_Icc.mpr hT) ht.2).trans (jumping_gronwall hT hQ hm ?_)
  intro s hs
  exact hh ι E Z s hs (hm.mono (Icc_subset_Icc_right hs.2))
    (fun _ hr => hn _ (Icc_subset_Icc_right hs.2 hr))
    (hi.mono_set (Ioc_subset_Ioc_right hs.2))
    (fun _ hr => hz _ (Ioc_subset_Ioc_right hs.2 hr)) (he s hs) (hv s hs)

end SingleControl.Pulse.Cartesian.History
