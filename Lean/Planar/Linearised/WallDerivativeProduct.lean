module

public import Planar.Linearised.Material

/-! # A product rule for a strongly differentiable family

The same dense domain works for the value and its time derivative.
The primitive identity passes to the completion using joint continuity.
The slope formula then gives the rule for a varying argument.
-/

@[expose] public noncomputable section
namespace Planar.Linearised.Perturbation

open Set Filter MeasureTheory
open scoped Topology
variable {S : ℝ} {E D : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
local notation "I" => Time S
set_option maxHeartbeats 600000

theorem time_derivative (hS : 0 ≤ S) (M N : Perturbation S E) (e : D → E)
    (hd : DenseRange e)
    (he : ∀ v, ∃ f : ℝ → E, ∀ a : I,
      f a = M.op a (e v) ∧ HasDerivAt f (N.op a (e v)) a)
    (t : ℝ) (ht : t ∈ Icc 0 S) (v : E) :
    HasDerivWithinAt (fun r => M.op (projIcc 0 S hS r) v)
      (N.op (projIcc 0 S hS t) v) (Icc 0 S) t := by
  let c := projIcc 0 S hS
  have hc : Continuous c := continuous_projIcc
  let d := fun y r => N.op (c r) y
  have hn : Continuous (Function.uncurry d) :=
    N.strong.comp ((hc.comp continuous_snd).prodMk continuous_fst)
  have hn' (y : E) : Continuous (d y) := hn.comp (continuous_const.prodMk continuous_id)
  have hu (a : ℝ) (ha : a ∈ Icc 0 S) :
      M.op (c a) v = M.op (c 0) v + ∫ r in (0:ℝ)..a, d v r := by
    refine hd.induction_on v ?_ ?_
    · apply isClosed_eq (M.op (c a)).continuous
      apply Continuous.add (M.op (c 0)).continuous
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hn continuous_const
    · intro w
      obtain ⟨f,hf⟩ := he w
      have hdw (r : ℝ) (hr : r ∈ uIcc 0 a) : HasDerivAt f (d (e w) r) r := by
        have hh := uIcc_subset_Icc (left_mem_Icc.mpr hS) ha hr
        unfold d c
        rw [projIcc_of_mem hS hh]
        exact (hf ⟨r,hh⟩).2
      have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hdw ((hn' (e w)).intervalIntegrable 0 a)
      have hz (r : ℝ) (hr : r ∈ Icc 0 S) : M.op (c r) (e w) = f r := by
        unfold c
        rw [projIcc_of_mem hS hr]
        exact (hf ⟨r,hr⟩).1.symm
      rw [hi, hz a ha, hz 0 (left_mem_Icc.mpr hS)]
      abel
  have hp := (intervalIntegral.integral_hasDerivAt_right ((hn' v).intervalIntegrable 0 t)
    ((hn' v).stronglyMeasurableAtFilter _ _) (hn' v).continuousAt).const_add (M.op (c 0) v)
  exact hp.hasDerivWithinAt.congr hu (hu t ht)

omit [CompleteSpace E] in
theorem product_rule (hS : 0 ≤ S) (M : Perturbation S E)
    {t : ℝ} {v : ℝ → E} {u y : E}
    (hv : HasDerivWithinAt v u (Icc 0 S) t)
    (hy : HasDerivWithinAt (fun r => M.op (projIcc 0 S hS r) (v t)) y (Icc 0 S) t) :
    HasDerivWithinAt (fun r => M.op (projIcc 0 S hS r) (v r))
      (M.op (projIcc 0 S hS t) u + y) (Icc 0 S) t := by
  rw [hasDerivWithinAt_iff_tendsto_slope] at hv hy ⊢
  let c := projIcc 0 S hS
  have hc : Continuous c := continuous_projIcc
  have h := (M.strong.continuousAt.tendsto.comp
    (hc.continuousWithinAt.tendsto.prodMk_nhds hv)).add hy
  refine h.congr (fun r => ?_)
  simp only [Function.comp_apply, slope_def_module, map_smul, map_sub, ← smul_add]
  congr 1
  abel

end Planar.Linearised.Perturbation
