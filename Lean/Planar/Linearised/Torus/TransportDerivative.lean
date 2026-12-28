module

public import Planar.Linearised.Torus.Clock
public import Planar.Linearised.Material

/-! # Differentiating transport on the closed physical interval

To differentiate a mild solution at t, first pull both w(r) and w(t)
back to t. The difference vanishes at r = t. Its difference quotient
can be pushed forward by strong continuity alone.
-/

@[expose] public noncomputable section
namespace Planar.Linearised

open Set Filter MeasureTheory
open scoped Topology ContDiff
variable {S : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
local notation "I" => Time S

theorem Kernel.Mild.eulerian_derivative {U : Kernel S E} {N : Perturbation S E}
    {x : E} {g : C(Time S,E)} {s : I} {w : Time S → E}
    (h : U.Mild N x g s w) (hu : U.Transport) (t : I) {a : E}
    (ha : HasDerivWithinAt (fun r => U.op t (U.clip r) (w t)) a (Icc 0 S) t) :
    HasDerivWithinAt (fun r => w (U.clip r)) (g t - N.op t (w t) - a) (Icc 0 S) t := by
  have hd := (h.material_derivative hu t t).sub ha
  rw [hu.diag, hasDerivWithinAt_iff_tendsto_slope] at hd
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hc : Tendsto U.clip (𝓝[Icc 0 S \ {(t : ℝ)}] (t : ℝ)) (𝓝 t) := by
    simpa only [U.clip_eq] using
      (U.clip_continuous.continuousWithinAt (s := Icc 0 S \ {(t : ℝ)}) (x := (t : ℝ))).tendsto
  have ht := U.strong.continuousAt.tendsto.comp ((hc.prodMk_nhds (tendsto_const_nhds (x := t))).prodMk_nhds hd)
  rw [show slope (fun r => w (U.clip r)) (t : ℝ) =
      (fun r => (r - (t:ℝ))⁻¹ • (w (U.clip r) - w t)) by
    funext r
    rw [slope_def_module, U.clip_eq]]
  simpa only [Function.comp_def, slope_def_module, Pi.sub_apply, map_smul, map_sub, U.clip_eq, hu.comp,
    hu.diag, sub_self, sub_zero] using! ht

namespace Periodic.Clock

/-- A primitive identity in physical time can be checked in the open
auxiliary interval. Continuity gives both end values. No derivative of
the inverse clock occurs. -/
theorem primitive {z d : ℝ → E} (hz : Continuous z) (hd : Continuous d)
    (he : 0 < S → ∀ r ∈ Ioo 0 Real.pi, HasDerivAt z (deriv (σ S) r • d (σ S r)) r)
    (t : I) :
    z (inv S t) = z (inv S 0) + ∫ u in (0:ℝ)..(t:ℝ), d u := by
  rcases (t.property.1.trans t.property.2).eq_or_lt with h0 | hS
  · have ht : (t : ℝ) = 0 := le_antisymm (t.property.2.trans h0.ge) t.property.1
    simp [ht]
  let P := fun v => ∫ u in (0:ℝ)..v, d u
  have hp (v : ℝ) : HasDerivAt P (d v) v :=
    intervalIntegral.integral_hasDerivAt_right (hd.intervalIntegrable _ _)
      (hd.stronglyMeasurableAtFilter _ _) hd.continuousAt
  have hc : Continuous P := continuous_iff_continuousAt.mpr fun v => (hp v).continuousAt
  let f := fun r => z r - P (σ S r)
  have hf : Continuous f := hz.sub (hc.comp (smooth S).continuous)
  have hzero (r : ℝ) (hr : r ∈ Ioo 0 Real.pi) : HasDerivAt f 0 r := by
    have h := (hp (σ S r)).scomp r (((smooth S).differentiable (by simp) r).hasDerivAt)
    simpa only [sub_self] using! (he hS r hr).sub h
  have hconst (r : ℝ) (hr : r ∈ Icc 0 Real.pi) : f r = f 0 := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.1 hf.continuousOn
      (fun x hx => hzero x ⟨hx.1, hx.2.trans_le hr.2⟩) (intervalIntegrable_const (μ := volume))
    rw [intervalIntegral.integral_zero, eq_comm, sub_eq_zero] at h
    exact h
  have heq := (hconst _ (inv_mem S t)).trans (hconst _ (inv_mem S 0)).symm
  rw [show f (inv S t) = z (inv S t) - P (σ S (inv S t)) by rfl,
    show f (inv S 0) = z (inv S 0) - P (σ S (inv S 0)) by rfl,
    right_inv t.property, right_inv (left_mem_Icc.mpr hS.le),
    show P 0 = 0 by simp [P], sub_zero] at heq
  exact sub_eq_iff_eq_add.mp heq

end Periodic.Clock
end Planar.Linearised
