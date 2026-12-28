module
public import SingleControl.ConeFrameTube

/-! # Integration of a flux solution with homogeneous Dirichlet boundary -/

@[expose] public noncomputable section
namespace SingleControl.Cone.Passive
open Set LocalizedBoundary LocalizedBoundary.Spatial MeasureTheory Filter Topology
open scoped InnerProductSpace ContDiff
set_option maxHeartbeats 600000

variable {Ω Γ : Set Plane} {T t : ℝ} {J : ℝ → H Ω}

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : ℝ → E}

def prim (u : ℝ → E) (t : ℝ) := ∫ r in (0:ℝ)..t, u r

@[simp] theorem prim_zero (u : ℝ → E) : prim u 0 = 0 := by simp [prim]

theorem prim_cont (hT : 0 ≤ T) (hu : IntegrableOn u (Icc 0 T)) :
    ContinuousOn (prim u) (Icc 0 T) := by
  rw [← uIcc_of_le hT] at hu ⊢
  exact intervalIntegral.continuousOn_primitive_interval hu

omit [NormedSpace ℝ E] in
theorem c_mem (hu : ContinuousOn u (Icc 0 T)) :
    MemLp u 2 (volume.restrict (Icc 0 T)) :=
  hu.memLp_of_subset_isCompact isCompact_Icc measurableSet_Icc (Subset.refl _)

omit [NormedSpace ℝ E] in
theorem prefix_int (hu : IntegrableOn u (Icc 0 T)) (ht : t ∈ Icc 0 T) :
    IntervalIntegrable u volume 0 t :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
    (hu.mono_set (Icc_subset_Icc_right ht.2))

omit [NormedSpace ℝ E] in
theorem prefix_cont (hu : ContinuousOn u (Icc 0 T)) (ht : t ∈ Icc 0 T) :
    IntervalIntegrable u volume 0 t := prefix_int (hu.integrableOn_Icc) ht

theorem prim_deriv [CompleteSpace E] (hu : ContinuousOn u (Icc 0 T)) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (prim u) (u t) t := by
  have hv := hu.mono (Ioo_subset_Icc_self (a := 0) (b := T))
  exact intervalIntegral.integral_hasDerivAt_right (prefix_cont hu (Ioo_subset_Icc_self ht))
    (hv.stronglyMeasurableAtFilter isOpen_Ioo _ ht) (hv.continuousAt (isOpen_Ioo.mem_nhds ht))

end

private def graph (Ω : Set Plane) : Submodule ℝ (Scalar Ω × H Ω) :=
  ((TestSpace Ω).subtype.prod (testGrad Ω)).range.topologicalClosure

private theorem graph_iff (u : Scalar Ω) (v : H Ω) :
    DirichletGraph u v ↔ (u,v) ∈ graph Ω := by
  constructor
  · rintro ⟨q,hq,hg⟩
    exact mem_closure_of_tendsto (hq.prodMk_nhds hg) (Eventually.of_forall fun n => ⟨q n,rfl⟩)
  · intro h
    obtain ⟨w,hw,ht⟩ := mem_closure_iff_seq_limit.mp h
    choose q hq using hw
    have hh : Tendsto (fun n => ((q n).val,testGrad Ω (q n))) atTop (𝓝 (u,v)) :=
      ht.congr (fun n => (hq n).symm)
    exact ⟨q,(continuous_fst.tendsto _).comp hh,(continuous_snd.tendsto _).comp hh⟩

theorem graph_prim {z : ℝ → Scalar Ω} {G : ℝ → H Ω}
    (hz : IntegrableOn z (Icc 0 T)) (hg : IntegrableOn G (Icc 0 T))
    (h : ∀ᵐ t ∂volume.restrict (Icc 0 T), DirichletGraph (z t) (G t)) (ht : t ∈ Icc 0 T) :
    DirichletGraph (prim z t) (prim G t) := by
  have hsub : Ioc 0 t ⊆ Icc 0 T := Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
  have hc : IsClosed (graph Ω : Set (Scalar Ω × H Ω)) :=
    Submodule.isClosed_topologicalClosure _
  rw [graph_iff,prim,prim,intervalIntegral.integral_of_le ht.1,
    intervalIntegral.integral_of_le ht.1,← integral_pair (hz.mono_set hsub) (hg.mono_set hsub)]
  apply (Submodule.Quotient.mk_eq_zero (graph Ω)).mp
  change (graph Ω).mkQL _ = 0
  rw [← (graph Ω).mkQL.integral_comp_comm ((hz.mono_set hsub).prodMk (hg.mono_set hsub))]
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub h] with r hr
  exact (Submodule.Quotient.mk_eq_zero (graph Ω)).mpr ((graph_iff _ _).mp hr)

variable (p : HeatPath 1 T (0 : Scalar Ω) J)

theorem grad_int : IntegrableOn p.G (Icc 0 T) :=
  p.dissipation.integrable (by norm_num)

theorem heat_pair (hj : IntegrableOn J (Icc 0 T)) (q : TestSpace Ω) (ht : t ∈ Icc 0 T) :
    ⟪q.val,p.z t⟫_ℝ = ⟪testGrad Ω q,prim J t - prim p.G t⟫_ℝ := by
  have he := p.equation q t ht
  simp only [p.initial,sub_zero,one_smul] at he
  rw [intervalIntegral.integral_sub (prefix_int hj ht) (prefix_int (grad_int p) ht)] at he
  exact he

theorem heat_prim (hT : 0 < T) (hj : IntegrableOn J (Icc 0 T)) :
    ∃ q : HeatPath 1 T (0 : Scalar Ω) (prim J),
      q.z = prim p.z ∧ q.G = prim p.G ∧
      ContinuousOn q.G (Icc 0 T) ∧ ∀ t ∈ Icc 0 T, DirichletGraph (q.z t) (q.G t) := by
  have hc := prim_cont hT.le (grad_int p)
  have hz : IntegrableOn p.z (Icc 0 T) := p.continuous.integrableOn_Icc
  have he := fun t => graph_prim hz (grad_int p) p.gradient (t := t)
  refine ⟨{ z := prim p.z
            G := prim p.G
            initial := prim_zero _
            continuous := prim_cont hT.le hz
            gradient := (ae_restrict_mem measurableSet_Icc).mono he
            dissipation := c_mem hc
            equation := ?_ },rfl,rfl,hc,he⟩
  intro v t ht
  simp only [prim_zero,sub_zero,one_smul]
  refine ((innerSL ℝ v.val).intervalIntegral_comp_comm (prefix_int hz ht)).symm.trans ?_
  refine Eq.trans ?_ ((innerSL ℝ (testGrad Ω v)).intervalIntegral_comp_comm
    (prefix_cont ((prim_cont hT.le hj).sub hc) ht))
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le ht.1]
  exact fun s hs => heat_pair p hj v (Icc_subset_Icc_right ht.2 hs)

end SingleControl.Cone.Passive
