module

public import SingleControl.PulseTerminal
public import SingleControl.PulseBalance
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# Recovering the free equation after the last slot

Every completed impulse contributes the same constant at both ends of
a later interval. Subtraction gives the unforced boundary equation,
retaining the shared body force.
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Cartesian
open Set Filter Topology MeasureTheory
open LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Cone.Rough
open scoped InnerProductSpace

set_option maxHeartbeats 1200000

variable {Ω Γ : Set Plane} {T K b : ℝ} {l : VelocityInterpolation Ω K}
  {x : H Ω} {f : Lp (H Ω) 2 (time T)} {F : Load Ω T} {u : V Ω T} {U : ℝ → H Ω}

def BodyOnly (b : ℝ) (F : Load Ω T) (f : Lp (H Ω) 2 (time T)) :=
  ∀ᵐ t ∂volume.restrict (Icc b T), F t = testPair (val Ω) (f t)

theorem final_balance (hb : 0 ≤ b) (hF : BodyOnly b F f)
    (htan : ∀ t ∈ Icc b T, U t ∈ Solenoidal Ω)
    (ha : U =ᵐ[time T] fun t => val Ω (u t))
    (he : ∃ E : ℝ, ∀ᵐ t ∂time T, ‖val Ω (u t)‖ ≤ E)
    (J : X Ω → ℝ)
    (hq : ∀ t ∈ Icc b T, ∀ z : X Ω,
      ⟪val Ω z,U t⟫_ℝ = ⟪val Ω z,x⟫_ℝ + (∫ r in (0:ℝ)..t, rhs l 1 u F r z) + J z) :
    FinalBalance l b f u U := by
  refine ⟨htan,ha,he,?_⟩
  intro s t hs hst ht z
  obtain ⟨E,hE⟩ := he
  have h₀ := hb.trans hs
  have hm : MemLp (rhs l 1 u F) 2 (time T) := by
    apply MemLp.add _ (Lp.memLp F)
    exact velocityRHS_memLp l 1 (Lp.memLp u) MemLp.zero hE
  have hi : IntegrableOn (fun r => rhs l 1 u F r z) (Icc 0 T) :=
    (eval_memLp z hm).integrable (by norm_num)
  have hi₀ := (intervalIntegrable_iff_integrableOn_Icc_of_le h₀).mpr
    (hi.mono_set (Icc_subset_Icc_right (hst.trans ht)))
  have hi₁ := (intervalIntegrable_iff_integrableOn_Icc_of_le hst).mpr
    (hi.mono_set (Icc_subset_Icc h₀ ht))
  have heq : (∫ r in s..t, rhs l 1 u F r z) = ∫ r in s..t, velocityRHS l 1 f u r z := by
    apply intervalIntegral.integral_congr_ae_restrict
    rw [uIoc_of_le hst]
    apply ae_restrict_of_ae_restrict_of_subset
      (Ioc_subset_Icc_self.trans (Icc_subset_Icc hs ht))
    filter_upwards [hF] with r hr
    simp only [rhs,Pi.add_apply,add_apply,hr,velocityRHS_apply,Pi.zero_apply,inner_zero_right]
    change _ + ⟪val Ω z,f r⟫_ℝ = _
    abel
  rw [hq t ⟨hs.trans hst,ht⟩,hq s ⟨hs,hst.trans ht⟩,
    ← intervalIntegral.integral_add_adjacent_intervals hi₀ hi₁,heq]
  abel

theorem path_final (a : Path l 1 x u F U) (hb : 0 ≤ b) (hf : BodyOnly b F f) :
    FinalBalance l b f u U := by
  obtain ⟨E,hE⟩ := isCompact_Icc.exists_bound_of_continuousOn a.continuous
  apply final_balance (x := x) hb hf
    (fun _ h => a.tangent _ (Icc_subset_Icc_left hb h)) a.agrees _ (fun _ => 0)
  · intro t ht z
    rw [add_zero]
    exact a.equation t (Icc_subset_Icc_left hb ht) z
  · refine ⟨E,?_⟩
    filter_upwards [a.agrees,ae_restrict_mem measurableSet_Icc] with t ht h
    rw [← ht]
    exact hE _ h

end SingleControl.Pulse.Cartesian
