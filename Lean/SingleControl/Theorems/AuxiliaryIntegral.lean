module

public import SingleControl.Theorems.AuxiliaryPrimitive
public import Mathlib.Analysis.Convex.Integral

/-! # Energy-space meanings of the exact spatial primitives -/

@[expose] public noncomputable section
namespace SingleControl.Theorems.Auxiliary
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology ContDiff

variable {X U Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [AddCommGroup Y] [Module ℝ Y] {s t : ℝ}

theorem integral_mem [CompleteSpace X] {E : Submodule ℝ X} (he : IsClosed (E : Set X))
    {D : ℝ → X} (hd : Continuous D) (hs : ∀ r ∈ Icc s t, D r ∈ E) :
    (∫ r in Icc s t, D r) ∈ E := by
  by_cases h : volume (Icc s t) = 0
  · simp [Measure.restrict_eq_zero.mpr h]
  have hf := (isCompact_Icc (a := s) (b := t)).measure_lt_top (μ := volume)
  rw [← measure_smul_setAverage D hf.ne]
  exact E.smul_mem _ (E.convex.set_average_mem he h hf.ne
    ((ae_restrict_mem measurableSet_Icc).mono hs) hd.integrableOn_Icc)

theorem read_continuous (i : Y →ₗ[ℝ] U) (R : Y →ₗ[ℝ] X)
    {C : ℝ} (hR : ∀ y, ‖R y‖ ≤ C * ‖i y‖)
    {D : ℝ → Y} (hi : Continuous (fun r => i (D r))) :
    Continuous (fun r => R (D r)) := by
  refine continuous_iff_continuousAt.mpr fun t => ?_
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hw := (tendsto_iff_norm_sub_tendsto_zero.mp (hi.tendsto t)).const_mul C
  rw [mul_zero] at hw
  refine squeeze_zero (fun r => norm_nonneg _) (fun r => ?_) hw
  simpa only [map_sub] using hR (D r - D t)

/-- No completeness or topology is needed on the smooth-field space.
Take the closed graph in the product of the uniform and energy spaces. -/
theorem read_integral [CompleteSpace U] [CompleteSpace X]
    (i : Y →ₗ[ℝ] U) (R : Y →ₗ[ℝ] X) {C : ℝ} (hR : ∀ y, ‖R y‖ ≤ C * ‖i y‖)
    {D : ℝ → Y} (hi : Continuous (fun r => i (D r))) {J : Y}
    (hJ : i J = ∫ r in Icc s t, i (D r)) :
    R J = ∫ r in Icc s t, R (D r) := by
  let G := (i.prod R).range
  have hG : ((∫ r in Icc s t, i (D r)), ∫ r in Icc s t, R (D r)) ∈
      G.topologicalClosure := by
    have hc := read_continuous i R hR hi
    rw [← integral_pair hi.integrableOn_Icc hc.integrableOn_Icc]
    exact integral_mem G.isClosed_topologicalClosure (hi.prodMk hc)
      fun r _ => G.le_topologicalClosure ⟨D r, rfl⟩
  have hb : closure (G : Set (U × X)) ⊆ {p | ‖p.2‖ ≤ C * ‖p.1‖} := by
    refine closure_minimal ?_ (isClosed_le continuous_snd.norm
      (continuous_const.mul continuous_fst.norm))
    rintro p ⟨y,rfl⟩
    exact hR y
  have hj : (i J, R J) ∈ G.topologicalClosure := G.le_topologicalClosure ⟨J,rfl⟩
  have hh := hb (G.topologicalClosure.sub_mem hj hG)
  simp only [mem_ofPred_eq,Prod.fst_sub,Prod.snd_sub,hJ,sub_self,norm_zero,
    mul_zero] at hh
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hh (norm_nonneg _)))

variable {K : Set Plane} [CompactSpace K] {D : ℝ → Plane → Plane}

def restriction (K : Set Plane) {u : Plane → Plane} (hu : Continuous u) : C(K,Plane) :=
  ⟨u ∘ Subtype.val,hu.comp continuous_subtype_val⟩

theorem restriction_continuous (K : Set Plane) (hd : Smooth D) :
    Continuous (fun r => restriction K (slice hd r).continuous) := by
  let H : C(ℝ × K,Plane) := ⟨fun p => D p.1 p.2, hd.continuous.comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))⟩
  exact H.curry.continuous

theorem restriction_integral (hd : Smooth D) (hst : s ≤ t) :
    restriction K (primitive_smooth hd hst).continuous =
      ∫ r in Icc s t, restriction K (slice hd r).continuous := by
  ext x : 1
  rw [ContinuousMap.integral_apply (restriction_continuous K hd).integrableOn_Icc]
  change primitive D s t x = ∫ r in Icc s t, D r x
  rw [primitive_eq D hst]

end SingleControl.Theorems.Auxiliary
