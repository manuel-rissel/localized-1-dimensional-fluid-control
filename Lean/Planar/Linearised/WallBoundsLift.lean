module

public import Planar.Linearised.WallBoundsTensor

/-! # Smooth time lifts of data on the closed slab

The lifted derivative is already continuous in every Sobolev norm.
The scalar fundamental theorem of calculus at each spatial point,
followed by injectivity of the H² realization, identifies the
Sobolev-valued primitive. No smooth extension in time is needed.
-/

@[expose] public noncomputable section
namespace Planar.Linearised.Wall.Sobolev
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff Topology
set_option maxHeartbeats 700000

variable {Ω Γ : Set Plane} (dom : Domain Ω Γ) {S : ℝ}

private theorem primitive {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [TopologicalSpace X] [CompactSpace X]
    (P : E →L[ℝ] C(X,ℝ)) (hP : Function.Injective P)
    {u v : ℝ → E} (hv : ContinuousOn v (Icc 0 S))
    (hd : ∀ x : X, ∀ t ∈ Icc 0 S,
      HasDerivWithinAt (fun r => P (u r) x) (P (v t) x) (Icc 0 S) t)
    (t : ℝ) (ht : t ∈ Icc 0 S) :
    HasDerivWithinAt u (v t) (Icc 0 S) t := by
  have hS := ht.1.trans ht.2
  let d := fun r => v (projIcc 0 S hS r)
  have hc : Continuous d := hv.comp_continuous
    (continuous_subtype_val.comp continuous_projIcc) (fun _ => Subtype.property _)
  have he (r : ℝ) (hr : r ∈ Icc 0 S) : u r = u 0 + ∫ s in (0:ℝ)..r, d s := by
    apply hP
    apply ContinuousMap.ext
    intro x
    let L := (ContinuousMap.evalCLM ℝ (M := ℝ) x).comp P
    have hi : (∫ s in (0:ℝ)..r, L (d s)) = L (u r) - L (u 0) := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := fun s => L (u s)) hr.1
      · exact fun s hs => (hd x s ⟨hs.1,hs.2.trans hr.2⟩).continuousWithinAt.mono
          (Icc_subset_Icc le_rfl hr.2)
      · intro s hs
        have hs' : s ∈ Ioo 0 S := ⟨hs.1, hs.2.trans_le hr.2⟩
        rw [show d s = v s by simp [d,projIcc_of_mem hS (Ioo_subset_Icc_self hs')]]
        exact (hd x s (Ioo_subset_Icc_self hs')).hasDerivAt (Icc_mem_nhds hs'.1 hs'.2)
      · exact (L.continuous.comp hc).intervalIntegrable _ _
    change L (u r) = L (u 0 + ∫ s in (0:ℝ)..r, d s)
    rw [map_add,← L.intervalIntegral_comp_comm (hc.intervalIntegrable 0 r),hi]
    abel
  have hh : HasDerivAt (fun y => u 0 + ∫ s in (0:ℝ)..y, d s) (d t) t :=
    (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).const_add _
  rw [show d t = v t by simp [d,projIcc_of_mem hS ht]] at hh
  exact hh.hasDerivWithinAt.congr he (he t ht)

include dom in
theorem slab_slices (f : ℝ → Plane → ℝ)
    (hf : ContDiffOn ℝ ∞ (Function.uncurry f) (Icc 0 S ×ˢ closure Ω)) :
    ∃ u : ℝ → Smooth, ContDiffOn ℝ ∞ (curveValue u) (Icc 0 S ×ˢ closure Ω) ∧
      ∀ t ∈ Icc 0 S, ∀ x ∈ closure Ω, (u t).val x = f t x := by
  have hs (t : ℝ) (ht : t ∈ Icc 0 S) : ContDiffOn ℝ ∞ (f t) (closure Ω) :=
    hf.comp ((contDiff_const (c := t)).prodMk contDiff_id).contDiffOn
      (fun _ hx => ⟨ht,hx⟩)
  choose! u hu using fun t ht => smooth_slice dom (hs t ht)
  exact ⟨u,hf.congr (fun p hp => hu p.1 hp.1 hp.2),fun t ht _ hx => hu t ht hx⟩

include dom in
theorem slab_time (hS : 0 < S) {u : ℝ → Smooth}
    (hu : ContDiffOn ℝ ∞ (curveValue u) (Icc 0 S ×ˢ closure Ω)) :
    ∃ v : ℝ → Smooth, ContDiffOn ℝ ∞ (curveValue v) (Icc 0 S ×ˢ closure Ω) ∧
      ∀ x ∈ closure Ω, ∀ t ∈ Icc 0 S,
        HasDerivWithinAt (fun r => (u r).val x) ((v t).val x) (Icc 0 S) t := by
  let g := fun t x => fderivWithin ℝ (curveValue u) (Icc 0 S ×ˢ closure Ω) (t,x) (1,0)
  have hg : ContDiffOn ℝ ∞ (Function.uncurry g) (Icc 0 S ×ˢ closure Ω) :=
    (hu.fderivWithin ((uniqueDiffOn_Icc hS).prod (unique_wall dom)) (by simp))
      |>.clm_apply contDiffOn_const
  obtain ⟨v,hv,he⟩ := slab_slices dom g hg
  refine ⟨v,hv,fun x hx t ht => ?_⟩
  rw [he t ht x hx]
  exact (hu.differentiableOn (by simp) (t,x) ⟨ht,hx⟩).hasFDerivWithinAt.comp_hasDerivWithinAt
    (f := fun r => (r,x)) t
    (((hasDerivAt_id' t).prodMk (hasDerivAt_const t x)).hasDerivWithinAt)
    (show MapsTo (fun r => (r,x)) (Icc 0 S) (Icc 0 S ×ˢ closure Ω) from fun _ hr => ⟨hr,hx⟩)

theorem slab_derivative (hS : 0 < S) {u v : ℝ → Smooth}
    (hv : ContDiffOn ℝ ∞ (curveValue v) (Icc 0 S ×ˢ closure Ω))
    (hd : ∀ x ∈ closure Ω, ∀ t ∈ Icc 0 S,
      HasDerivWithinAt (fun r => (u r).val x) ((v t).val x) (Icc 0 S) t)
    (m : ℕ) (t : ℝ) (ht : t ∈ Icc 0 S) :
    HasDerivWithinAt (fun r => ofSmooth dom m (u r)) (ofSmooth dom m (v t)) (Icc 0 S) t := by
  let P := (values dom).comp (lower dom 2 (m+2) (by omega))
  have hP : Function.Injective P := by
    intro a b h
    apply scalar_injective dom (m+2)
    have he := congrArg (WallData.sample dom 2) h
    simp only [P,ContinuousLinearMap.comp_apply,values,(values_exists dom).choose_spec,
      scalar_lower] at he
    exact he
  have hp (w : Smooth) : P (ofSmooth dom (m+2) w) =
      WallData.restrictTo dom (smooth w).continuous := by
    unfold P
    rw [ContinuousLinearMap.comp_apply,lower_smooth,values_smooth]
  have he : HasDerivWithinAt (fun r => ofSmooth dom (m+2) (u r))
      (ofSmooth dom (m+2) (v t)) (Icc 0 S) t := by
    apply primitive P hP (continuous_lift dom hS hv (m+2)) _ t ht
    intro x s hs
    simp only [hp]
    exact hd x x.property s hs
  have hh := (lower dom m (m+2) (by omega)).hasFDerivAt.comp_hasDerivWithinAt t he
  simpa only [Function.comp_def,lower_smooth] using hh

theorem smooth_of_slab {u : ℝ → Smooth}
    (hu : ContDiffOn ℝ ∞ (curveValue u) (Icc 0 S ×ˢ closure Ω)) :
    SmoothCurve dom S u := by
  intro m
  by_cases hS : 0 < S
  · apply contDiffOn_infty.mpr
    intro n
    induction n generalizing u with
    | zero =>
      rw [Nat.cast_zero,contDiffOn_zero]
      exact continuous_lift dom hS hu m
    | succ n ih =>
      obtain ⟨v,hv,hd⟩ := slab_time dom hS hu
      have he := slab_derivative dom hS hv hd m
      rw [Nat.cast_succ,contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc hS)]
      exact ⟨fun t ht => (he t ht).differentiableWithinAt,by simp,
        (ih hv).congr (fun t ht => (he t ht).derivWithin (uniqueDiffOn_Icc hS t ht))⟩
  · apply (contDiffOn_const (c := ofSmooth dom m (u 0))).congr
    intro t ht
    rw [show t = 0 from le_antisymm (ht.2.trans (le_of_not_gt hS)) ht.1]

theorem lift_slab (f : ℝ → Plane → ℝ)
    (hf : ContDiffOn ℝ ∞ (Function.uncurry f) (Icc 0 S ×ˢ closure Ω)) :
    ∃ b : ℝ → Smooth, SmoothCurve dom S b ∧
      ∀ t ∈ Icc 0 S, ∀ x ∈ closure Ω, (b t).val x = f t x := by
  obtain ⟨b,hb,he⟩ := slab_slices dom f hf
  exact ⟨b,smooth_of_slab dom hb,he⟩

end Planar.Linearised.Wall.Sobolev
