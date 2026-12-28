module
public import SingleControl.Theorems.SequencePeriodic
public import SingleControl.Theorems.FourierFamily

/-! # Proposition 3.3 on the prescribed-mean fibre

Translate the continuous family to the space of mean-zero variations before
matching either linear observations or a local submersion.
-/

@[expose] public noncomputable section
namespace SingleControl.Periodic.Sequence
open Set Filter MeasureTheory FlowAnalysis ControlFoundations ControlFoundations.Registry
open ControlFoundations.SobolevObservations (H forget variations)
open ControlFoundations.ForcedTerminal (difference_mem)
open Planar.FiniteControls (Signals total)
open Planar.Periodic (V)
open scoped Topology ContDiff
attribute [local irreducible] TorusSobolev.HasOrder

variable {ι : Type} [Fintype ι] {G : ι → C(Torus,Plane)}
  {r k : ℕ} {x : L2} {f : ℝ → L2} {ν T ε : ℝ}

/-- Attainable displacements from the target on the mean-zero fibre. -/
def displacements (G : ι → C(Torus,Plane)) (ν T : ℝ) (x : L2) (f : ℝ → L2) (v : V r) :
    Set (variations r) :=
  {q | ∃ α : ι → ℝ → ℝ, Signals T α ∧ ∃ u, Solution ν T x (total f G α) u ∧
    forget r (v.val + q.val) = u T}

variable (hν : 0 < ν) (hT : 0 < T) (hx : Velocity x)
  (hf : MemL2Hs (max 1 r - 1) T f) (hr : ∀ᵐ t ∂volume.restrict (Icc (0:ℝ) T), IsReal (f t))
  (hG : ∀ i, mean (toL2 (G i)) = 0) (hu : Along G (max 1 r) ν T x f)
  (v : V r) (hv : mean (forget r v.val) = mean x + ∫ t in (0:ℝ)..T, mean (f t))

include hν hT hx hf hr hG hu hv in
theorem dense_displacements : DenseFamilies (displacements G ν T x f v) := by
  intro P _ _ q δ hδ
  let z : C(P,V r) := ⟨fun p => v + variationInclusion r (q p),
    continuous_const.add ((variationInclusion r).continuous.comp q.continuous)⟩
  have hm (p : P) : mean (forget r (z p).val) = mean (forget r v.val) := by
    apply SobolevObservations.mean_eq_of_sub_mem
    change v.val + (q p).val - v.val ∈ variations r
    rw [add_sub_cancel_left]
    exact (q p).property
  obtain ⟨b,hb,a,ha,α,hα,y,hy,he⟩ := proposition_3_3_family hν hT hx hf hr hG hu
    z (fun p => (hm p).trans hv) (mul_pos period_pos hδ)
  let w : C(P,variations r) :=
    ⟨fun p => ⟨(y p).val - v.val, difference_mem (y p).property v.property
      ((hy p).2.trans (hm p))⟩,
      ((continuous_subtype_val.comp y.continuous).sub continuous_const).subtype_mk _⟩
  refine ⟨w,fun p => ?_,fun p => ?_⟩
  · obtain ⟨u,hs,ht⟩ := (hy p).1
    refine ⟨α p,(hα.extend ha.1 hb.2).admissible ha.1 hb.2 p,u,hs,?_⟩
    change forget r (v.val + ((y p).val - v.val)) = u T
    rwa [add_sub_cancel]
  · have he' := (ENNReal.ofReal_lt_ofReal_iff (mul_pos period_pos hδ)).mp
      (lt_of_le_of_lt (le_iSup (fun p => ENNReal.ofReal
        (hsNorm r (forget r (y p).val - forget r (z p).val))) p) he)
    rw [← map_sub, SobolevObservations.hsNorm_eq] at he'
    change ‖(y p).val - v.val - (q p).val‖ < δ
    rw [sub_sub]
    exact (mul_lt_mul_iff_right₀ period_pos).mp he'

private theorem physical_error {v : V r} {q : variations r} {u : ℝ → L2}
    (he : forget r (v.val + q.val) = u T) (hq : ‖q‖ < ε / period) :
    hsNorm r (u T - forget r v.val) < ε := by
  rw [← he, ← map_sub, SobolevObservations.hsNorm_eq, add_sub_cancel_left, mul_comm]
  exact (lt_div_iff₀ period_pos).mp hq

include hν hT hx hf hr hG hu hv in
/-- Linear observations need no rank condition, including on the mean-zero fibre. -/
theorem write_linear (L : V r →L[ℝ] (Fin k → ℝ)) (hε : 0 < ε) :
    ∃ α : ι → ℝ → ℝ, Signals T α ∧
      ∃ u : ℝ → L2, Solution ν T x (total f G α) u ∧
        ∃ y : V r, forget r y.val = u T ∧ hsNorm r (u T - forget r v.val) < ε ∧
          L y = L v := by
  obtain ⟨q,⟨α,hα,u,hs,he⟩,hq,hl⟩ :=
    linear_match (dense_displacements hν hT hx hf hr hG hu v hv)
      (L.comp (variationInclusion r)) 0 (div_pos hε period_pos)
  rw [sub_zero] at hq
  have hl' : L (variationInclusion r q) = 0 := hl.trans (L.comp (variationInclusion r)).map_zero
  exact ⟨α,hα,u,hs,v + variationInclusion r q,he,physical_error he hq,
    (map_add L v _).trans ((congrArg (L v + ·) hl').trans (add_zero _))⟩

include hν hT hx hf hr hG hu hv in
/-- Local C¹ observations on the terminal velocity space. Surjectivity is
required only along the allowed variations, and the endpoint belongs to U. -/
theorem write_nonlinear {U : Set (V r)} (hU : U ∈ 𝓝 v) (F : V r → Fin k → ℝ)
    (hF : ContDiffOn ℝ 1 F U)
    (hs : ∀ y : Fin k → ℝ, ∃ w : V r, mean (forget r w.val) = 0 ∧ fderiv ℝ F v w = y)
    (hε : 0 < ε) :
    ∃ α : ι → ℝ → ℝ, Signals T α ∧
      ∃ u : ℝ → L2, Solution ν T x (total f G α) u ∧
        ∃ y : V r, forget r y.val = u T ∧ y ∈ U ∧ hsNorm r (u T - forget r v.val) < ε ∧
          F y = F v := by
  obtain ⟨J,D,hJ,hc,hd,honto⟩ := Theorems.fibre_restriction v hU F hF hs
  obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨q,⟨α,hα,u,hsol,he⟩,hq,hj⟩ :=
    nonlinear_match (dense_displacements hν hT hx hf hr hG hu v hv)
      hc hd honto (lt_min (div_pos hε period_pos) hδ)
  rw [sub_zero] at hq
  obtain ⟨he₁,he₂⟩ := lt_min_iff.mp hq
  refine ⟨α,hα,u,hsol,v + variationInclusion r q,he,hsub ?_,physical_error he he₁,?_⟩
  · rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left]
    exact he₂
  · rw [← hJ,← hJ v]
    change J (v.val + q.val) = J v.val
    simpa only [Submodule.coe_zero,add_zero] using hj

end SingleControl.Periodic.Sequence
