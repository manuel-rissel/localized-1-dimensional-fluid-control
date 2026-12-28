module

public import Planar.Linearised.WallBoundsSmooth

/-! # Smooth representatives of data given only on the closed region

Inward directions form an open half space at a boundary point.
Consequently derivatives on the closed region are unique. Extending
each scalar derivative continuously yields a classical family, to
which the wall extension theorem applies.
-/

@[expose] public noncomputable section
namespace Planar.Linearised.Wall.Sobolev
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff Topology
set_option maxHeartbeats 650000

variable {Ω Γ : Set Plane} (dom : Domain Ω Γ)

include dom in
theorem unique_wall : UniqueDiffOn ℝ (closure Ω) := by
  intro x hx
  by_cases hi : x ∈ Ω
  · exact (dom.isOpen.uniqueDiffOn x hi).closure
  have hw : x ∈ frontier Ω := ⟨hx,fun h => hi (interior_subset h)⟩
  obtain ⟨ρ,hρ,h₀,hn,hs⟩ := dom.smooth x hw
  let D := fderiv ℝ ρ x
  have hneg : ∃ w : Plane, D w < 0 := by
    by_contra! h
    have hz (w : Plane) : fderiv ℝ ρ x w = 0 :=
      le_antisymm (neg_nonneg.mp (by rw [← map_neg]; exact h (-w))) (h w)
    apply hn
    ext i
    fin_cases i <;> simp [hz]
  have hm : {w : Plane | D w < 0} ⊆ tangentConeAt ℝ Ω x := by
    intro w hw
    have hp : HasDerivAt (fun s : ℝ => x + s • w) w 0 := by
      simpa using ((hasDerivAt_id' (0:ℝ)).smul_const w).const_add x
    have hq : HasDerivAt (fun s : ℝ => ρ (x + s • w)) (D w) 0 := by
      simpa [D,Function.comp_def] using
        (hρ.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0 hp
    have ht : Tendsto (fun s : ℝ => x + s • w) (𝓝[>] 0) (𝓝 x) := by
      simpa using (hp.continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi (0:ℝ))))
    refine mem_tangentConeAt_of_add_smul_mem (tendsto_id'.mpr <| nhdsGT_le_nhdsNE 0) ?_
    filter_upwards [hq.tendsto_slope_zero_right.eventually (eventually_lt_nhds hw),
      ht.eventually hs,self_mem_nhdsWithin] with t ht' he hpos
    simp only [zero_add, zero_smul, add_zero,h₀,sub_zero,smul_eq_mul] at ht'
    exact he.mpr (neg_of_mul_neg_right ht' (inv_nonneg.mpr (le_of_lt hpos)))
  obtain ⟨w,hw⟩ := hneg
  have hspan : Submodule.span ℝ (tangentConeAt ℝ Ω x) = ⊤ := by
    apply Submodule.eq_top_of_nonempty_interior'
    refine ⟨w,interior_mono (hm.trans Submodule.subset_span) ?_⟩
    rw [(isOpen_lt D.continuous continuous_const).interior_eq]
    exact hw
  rw [uniqueDiffWithinAt_closure,uniqueDiffWithinAt_iff,hspan]
  exact ⟨by simp,hx⟩

private theorem continuous_extension {f : Plane → ℝ} (hf : ContinuousOn f (closure Ω)) :
    ∃ g : Plane → ℝ, Continuous g ∧ EqOn g f (closure Ω) := by
  let F : C(closure Ω,ℝ) := ⟨_,continuousOn_iff_continuous_domRestrict.mp hf⟩
  obtain ⟨G,hG⟩ := ContinuousMap.exists_restrict_eq isClosed_closure F
  exact ⟨G,G.continuous,fun x hx => DFunLike.congr_fun hG ⟨x,hx⟩⟩

include dom in
theorem smooth_slice {f : Plane → ℝ} (hf : ContDiffOn ℝ ∞ f (closure Ω)) :
    ∃ v : Smooth, EqOn v.val f (closure Ω) := by
  let W := {g : Plane → ℝ // Continuous g ∧ ContDiffOn ℝ ∞ g (closure Ω)}
  let d (i : Fin 2) := vectorEquiv.symm (unit i)
  have step (i : Fin 2) (v : W) : ∃ w : W, ∀ x ∈ Ω,
      w.val x = fderiv ℝ v.val x (d i) := by
    have hg : ContDiffOn ℝ ∞
        (fun x => fderivWithin ℝ v.val (closure Ω) x (d i)) (closure Ω) :=
      (v.property.2.fderivWithin (unique_wall dom) (by simp)).clm_apply contDiffOn_const
    obtain ⟨g,hg',he⟩ := continuous_extension hg.continuousOn
    refine ⟨⟨g,hg',hg.congr (fun _ hx => he hx)⟩,fun x hx => ?_⟩
    have hu := fderivWithin_of_mem_nhds (𝕜 := ℝ) (f := v.val)
      (mem_of_superset (dom.isOpen.mem_nhds hx) (subset_closure (s := Ω)))
    exact (he (subset_closure hx)).trans (congrArg (fun A : Plane →L[ℝ] ℝ => A (d i)) hu)
  choose D hd using step
  obtain ⟨g,hg,he⟩ := continuous_extension hf.continuousOn
  let q (l : List (Fin 2)) : W := l.foldr D (⟨g,hg,hf.congr (fun _ hx => he hx)⟩ : W)
  let p (l : List (Fin 2)) := (q l).val ∘ vectorEquiv.symm
  have hc : ClassicalFamily Ω p := by
    refine ⟨fun l => (q l).property.1.comp vectorEquiv.symm.continuous,?_⟩
    rintro l i _ ⟨x,hx,rfl⟩
    have hn : closure Ω ∈ 𝓝 x := mem_of_superset (dom.isOpen.mem_nhds hx) subset_closure
    have hv := ((q l).property.2.differentiableOn (by simp) x (subset_closure hx))
      |>.differentiableAt hn
    have ht : HasDerivAt (fun t : ℝ => x + t • d i) (d i) 0 := by
      simpa using ((hasDerivAt_id' (0:ℝ)).smul_const (d i)).const_add x
    have hh := hv.hasFDerivAt.comp_hasDerivAt_of_eq (0:ℝ) ht (by simp)
    simp only [p,Function.comp_apply,map_add,map_smul,vectorEquiv.symm_apply_apply]
    rw [show q (i :: l) = D i (q l) from rfl,hd i (q l) x hx]
    exact hh
  have hi := hf.mono (subset_closure (s := Ω))
  obtain ⟨u,hu,hu'⟩ := global_of_local dom.isOpen hi (by
    intro x hx
    obtain ⟨a,ha⟩ := dom.local_smooth_extension p hc x hx
    refine ⟨a,?_⟩
    filter_upwards [ha] with y hy
    refine ⟨hy.1,fun hy' => ?_⟩
    rw [hy.2 hy']
    simp only [p,Function.comp_apply,vectorEquiv.symm_apply_apply]
    exact he (subset_closure hy'))
  have he' : EqOn u g Ω := fun x hx => (hu' hx).trans (he (subset_closure hx)).symm
  exact ⟨⟨u,hu⟩,(he'.closure hu.continuous hg).trans he⟩

end Planar.Linearised.Wall.Sobolev
