module

public import Planar.Linearised.Duhamel

/-! # Differentiation in coordinates transported by the reference flow

The reference time need not coincide with the initial time. Differentiation
uses only strong continuity of transport and the fundamental theorem of
calculus. It therefore applies to L² data, with no spatial derivative of
the initial vorticity.
-/
@[expose] public noncomputable section
namespace Planar.Linearised.Kernel
open Set MeasureTheory
variable {S : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
local notation "I" => Time S
variable {U : Kernel S E} {N : Perturbation S E} {x : E} {g : C(Time S,E)} {s : Time S}
  {w : Time S → E}
set_option maxHeartbeats 1500000

theorem Mild.transported (h : U.Mild N x g s w) (hu : U.Transport) (b t : I) :
    U.op b t (w t) = U.op b s x + (∫ r in (s:ℝ)..(t:ℝ), U.carry b g r) -
      ∫ r in (s:ℝ)..(t:ℝ), U.carry b (fun a => N.op a (w a)) r := by
  have hc : Continuous (fun a => N.op a (w a)) := N.strong.comp (continuous_id.prodMk h.1)
  rw [h.2 t,map_sub,map_add,hu.comp,
    ← (U.op b t).intervalIntegral_comp_comm ((U.carry_continuous t g.continuous).intervalIntegrable _ _),
    ← (U.op b t).intervalIntegral_comp_comm ((U.carry_continuous t hc).intervalIntegrable _ _)]
  simp only [carry,hu.comp]

/-- Derivative at every time, one-sided at the endpoints. -/
theorem Mild.material_derivative (h : U.Mild N x g s w) (hu : U.Transport) (b t : I) :
    HasDerivWithinAt (fun r : ℝ => U.op b (U.clip r) (w (U.clip r)))
      (U.op b t (g t - N.op t (w t))) (Icc 0 S) t := by
  have hi (v : I → E) (hv : Continuous v) :
      HasDerivAt (fun a : ℝ => ∫ r in (s:ℝ)..a, U.carry b v r) (U.op b t (v t)) t := by
    have hc := U.carry_continuous b hv
    have hd := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable s t)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
    simpa only [carry,clip_eq] using hd
  have hn : Continuous fun a => N.op a (w a) := N.strong.comp (continuous_id.prodMk h.1)
  have hd := ((hi g g.continuous).const_add (U.op b s x)).sub (hi _ hn)
  rw [map_sub]
  refine hd.hasDerivWithinAt.congr ?_ ?_
  · intro r hr
    have he := h.transported hu b (U.clip r)
    rw [show (U.clip r : ℝ) = r from congrArg Subtype.val (projIcc_of_mem U.time hr)] at he
    exact he
  · simp only [clip_eq]
    exact h.transported hu b t

end Planar.Linearised.Kernel
