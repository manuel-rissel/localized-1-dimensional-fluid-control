module
public import SingleControl.ConeTraceArcs
public import Mathlib.Analysis.Normed.Operator.Extend

/-! # The graph of the tangential trace -/

@[expose] public noncomputable section
namespace SingleControl.Cone.Rough
open Set LocalizedBoundary LocalizedBoundary.Spatial MeasureTheory Filter Topology
open scoped InnerProductSpace ContDiff
set_option maxHeartbeats 440000

variable {Ω Γ : Set Plane} {u : Plane → Vec} {Y : Plane → Plane}
  {j : H1 Ω} {M : ℝ}
open Planar.ArcControl
variable {c : Arcs Ω Γ}

/-- A linear relation satisfying a norm bound extends to a bounded map
on the ambient Hilbert space. We extend first on the closure and then
project onto the closure. -/
theorem extend_graph {J E : Type} [NormedAddCommGroup J] [InnerProductSpace ℝ J]
    [CompleteSpace J] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (S : Submodule ℝ (J × E))
    (hb : ∃ C : ℝ, ∀ j u, (j,u) ∈ S → ‖u‖ ≤ C * ‖j‖) :
    ∃ A : J →L[ℝ] E, ∀ j u, (j,u) ∈ S → A j = u := by
  let i : S →ₗ[ℝ] J := (LinearMap.fst ℝ J E).comp S.subtype
  let v : S →ₗ[ℝ] E := (LinearMap.snd ℝ J E).comp S.subtype
  let K := (LinearMap.range i).topologicalClosure
  have : CompleteSpace K :=
    @IsClosed.completeSpace_coe _ _ _ _ (LinearMap.range i).isClosed_topologicalClosure
  let e := i.codRestrict K (fun x => (LinearMap.range i).le_topologicalClosure
    (LinearMap.mem_range_self i x))
  have he : DenseRange e := by
    apply Metric.denseRange_iff.mpr
    intro x r hr
    have hx : x.val ∈ closure (range i) := x.property
    obtain ⟨_,⟨y,rfl⟩,hy⟩ := Metric.mem_closure_iff.mp hx r hr
    exact ⟨y,hy⟩
  obtain ⟨C,hC⟩ := hb
  have hp : ∃ C : ℝ, ∀ x, ‖v x‖ ≤ C * ‖e x‖ := ⟨C,fun x => hC _ _ x.property⟩
  refine ⟨(v.extendOfNorm e).comp K.orthogonalProjectionOnto,?_⟩
  intro j u hu
  let x : S := ⟨(j,u),hu⟩
  change v.extendOfNorm e (K.orthogonalProjectionOnto (e x).val) = v x
  rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,
    LinearMap.extendOfNorm_eq he hp]

def tau (c : Arcs Ω Γ) (u : Plane → Vec) (y : ℝ) := ⟪u (c.ξ y),turn (c.n y)⟫_ℝ

theorem tau_continuous (c : Arcs Ω Γ) (hu : Continuous u) : Continuous (tau c u) :=
  (hu.comp c.smooth.continuous).inner (turn.continuous.comp c.regular.continuous)

theorem tau_mem (c : Arcs Ω Γ) (hu : Continuous u) : MemLp (tau c u) 2 (Inlet.ds c) := by
  have hc := tau_continuous c hu
  obtain ⟨C,hC⟩ := (isCompact_Icc.union isCompact_Icc).exists_bound_of_continuousOn
    (hc.continuousOn (s := Icc 0 c.L ∪ Icc c.d c.e))
  refine MemLp.of_bound hc.aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
    (show MeasurableSet (Planar.ArcControl.region c) from
      measurableSet_Ioo.union measurableSet_Ioo)] with y hy
  exact hC _ (union_subset_union Ioo_subset_Icc_self Ioo_subset_Icc_self hy)

def smoothGraph (c : Arcs Ω Γ) : Submodule ℝ (H1 Ω × Lp ℝ 2 (Inlet.ds c)) where
  carrier := {p | ∃ u : Plane → Vec, ContDiff ℝ ∞ u ∧
    ⇑(p.1.val 0) =ᵐ[volume.restrict Ω] u ∧ ⇑p.2 =ᵐ[Inlet.ds c] tau c u}
  zero_mem' := by
    refine ⟨0,contDiff_const,Lp.coeFn_zero _ _ _,?_⟩
    exact (Lp.coeFn_zero _ _ _).trans (Eventually.of_forall fun _ => (inner_zero_left _).symm)
  add_mem' := by
    rintro ⟨j,a⟩ ⟨k,b⟩ ⟨u,hu,he,ha⟩ ⟨v,hv,hf,hb⟩
    refine ⟨u+v,hu.add hv,(Lp.coeFn_add (j.val 0) (k.val 0)).trans (he.add hf),?_⟩
    filter_upwards [Lp.coeFn_add a b,ha,hb] with y hy h₁ h₂
    exact hy.trans (by simp only [Pi.add_apply,h₁,h₂,tau,inner_add_left])
  smul_mem' := by
    rintro r ⟨j,a⟩ ⟨u,hu,he,ha⟩
    refine ⟨r • u,hu.const_smul r,(Lp.coeFn_smul r (j.val 0)).trans ?_,?_⟩
    · exact he.mono fun _ hx => congrArg (r • ·) hx
    filter_upwards [Lp.coeFn_smul r a,ha] with y hy h₁
    exact hy.trans (by simp only [Pi.smul_apply,h₁,tau,real_inner_smul_left,smul_eq_mul])

theorem tau_le (c : Arcs Ω Γ) (u : Plane → Vec) {y : ℝ}
    (hy : y ∈ Planar.ArcControl.region c) : ‖tau c u y‖ ≤ ‖u (c.ξ y)‖ := by
  obtain ⟨ρ,_,_,hn,_,he⟩ := c.normal y
    (union_subset_union Ioo_subset_Icc_self Ioo_subset_Icc_self hy)
  have h₀ : ‖turn (c.n y)‖ = 1 := by
    rw [Arc.turn_norm,he,norm_smul_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn)]
  exact (norm_inner_le_norm _ _).trans_eq (by rw [h₀,mul_one])

theorem bounded_graph (h : Domain Ω Γ) (c : Arcs Ω Γ) :
    ∃ C : ℝ, ∀ j a, (j,a) ∈ smoothGraph c → ‖a‖ ≤ C * ‖j‖ := by
  obtain ⟨C,hC,hb⟩ := arc_trace h c
  refine ⟨√C,?_⟩
  rintro j a ⟨u,hu,he,ha⟩
  have hi : Integrable (fun y => ‖u (c.ξ y)‖^2) (Inlet.ds c) :=
    (((hu.continuous.comp c.smooth.continuous).norm.pow 2).continuousOn.integrableOn_compact
      (isCompact_Icc.union isCompact_Icc)).mono_set
      (union_subset_union Ioo_subset_Icc_self Ioo_subset_Icc_self)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt hC,Lp.norm_sq_eq_integral_norm_sq]
  refine (integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _) hi ?_).trans
    (hb j u hu he)
  filter_upwards [ha,ae_restrict_mem (μ := (volume : Measure ℝ))
    (show MeasurableSet (Planar.ArcControl.region c) from
      measurableSet_Ioo.union measurableSet_Ioo)] with y hy hy'
  simp only [hy]
  exact pow_le_pow_left₀ (norm_nonneg _) (tau_le c u hy') _

/-- A bounded trace on H¹ which agrees with the tangential component
of every smooth velocity in the physical arclength coordinates. -/
theorem tangent_trace (h : Domain Ω Γ) (c : Arcs Ω Γ) :
    ∃ A : H1 Ω →L[ℝ] Lp ℝ 2 (Inlet.ds c),
      ∀ (j : H1 Ω) (u : Plane → Vec), ContDiff ℝ ∞ u →
        ⇑(j.val 0) =ᵐ[volume.restrict Ω] u → ⇑(A j) =ᵐ[Inlet.ds c] tau c u := by
  refine (extend_graph (smoothGraph c) (bounded_graph h c)).elim ?_
  intro A hA
  refine ⟨A,?_⟩
  intro j u hu he
  have hm := tau_mem c hu.continuous
  rw [hA j (hm.toLp _) ⟨u,hu,he,hm.coeFn_toLp⟩]
  exact hm.coeFn_toLp
end SingleControl.Cone.Rough
