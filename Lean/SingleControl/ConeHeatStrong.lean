module
public import SingleControl.ConeHeatRegular

/-! # The pointwise Poisson equation for the passive heat flow -/

@[expose] public noncomputable section
namespace SingleControl.Cone.Passive
open Set LocalizedBoundary LocalizedBoundary.Spatial MeasureTheory Filter Topology
open scoped InnerProductSpace ContDiff
set_option maxHeartbeats 600000

variable {Ω Γ : Set Plane} {T t : ℝ} {J : ℝ → H Ω}

variable {M : Scalar Ω →L[ℝ] H Ω} {α : ℝ → ℝ} {Z : ℝ → Scalar Ω}

theorem transport_test (hd : DriftMultiplier M)
    {z : Scalar Ω} {G : H Ω} (hg : DirichletGraph z G) (q : TestSpace Ω) :
    ⟪testGrad Ω q,M z⟫_ℝ = -⟪q.val,M.adjoint G⟫_ℝ := by
  have hq : DirichletGraph q.val (testGrad Ω q) :=
    ⟨fun _ => q,tendsto_const_nhds,tendsto_const_nhds⟩
  have he := hd.cancel (hq.sub hg)
  rw [map_sub,inner_sub_left,inner_sub_right,inner_sub_right,hd.test q,hd.cancel hg] at he
  rw [ContinuousLinearMap.adjoint_inner_right,real_inner_comm G]
  linarith

/-- The homogeneous reduced equation. Z is the scalar divergence
of the prescribed external flux. -/
structure SmoothPath (T : ℝ) (M : Scalar Ω →L[ℝ] H Ω) (α : ℝ → ℝ)
    (Z : ℝ → Scalar Ω) where
  u : ℝ → Scalar Ω
  v : ℝ → Scalar Ω
  G : ℝ → H Ω
  flat_u : ∀ n, Flat T n u
  flat_v : ∀ n, Flat T n v
  flat_G : ∀ n, Flat T n G
  time : ∀ t ∈ Ioo 0 T, HasDerivAt u (v t) t
  poisson : ∀ t ∈ Icc 0 T, WeakPoisson (v t + α t • M.adjoint (G t) + Z t) (u t) (G t)

private theorem point_pair (hT : 0 < T) (p : HeatPath 1 T (0 : Scalar Ω) J)
    (hj : ContinuousOn J (Icc 0 T)) (hg : ContinuousOn (grad ∘ p.z) (Icc 0 T))
    (v : ℝ → Scalar Ω) (hv : ContinuousOn v (Icc 0 T))
    (hd : ∀ t ∈ Ioo 0 T, HasDerivAt p.z (v t) t)
    (q : TestSpace Ω) (ht : t ∈ Icc 0 T) :
    ⟪q.val,v t⟫_ℝ = ⟪testGrad Ω q,J t-grad (p.z t)⟫_ℝ := by
  let A := innerSL ℝ q.val
  let B := innerSL ℝ (testGrad Ω q)
  let a : ℝ → ℝ := fun t => A (v t)
  let b : ℝ → ℝ := fun t => B (J t-grad (p.z t))
  have ha : ContinuousOn a (Icc 0 T) := A.continuous.comp_continuousOn hv
  have hb : ContinuousOn b (Icc 0 T) := B.continuous.comp_continuousOn (hj.sub hg)
  have he : EqOn a b (Ioo 0 T) := by
    intro s hs
    have he' : A ∘ p.z =ᶠ[𝓝 s] B ∘ (prim J - prim (grad ∘ p.z)) := by
      filter_upwards [isOpen_Ioo.mem_nhds hs] with r hr
      have hi := Ioo_subset_Icc_self hr
      rw [Function.comp_apply,Function.comp_apply,Pi.sub_apply,prim,prim,
        intervalIntegral.integral_of_le hi.1,intervalIntegral.integral_of_le hi.1]
      have hh := heat_pair p hj.integrableOn_Icc q hi
      rw [prim,prim,intervalIntegral.integral_of_le hi.1,intervalIntegral.integral_of_le hi.1] at hh
      rw [integral_congr_ae (ae_restrict_of_ae_restrict_of_subset
        (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hi.2)) (grad_ae p))]
      exact hh
    exact (A.hasFDerivAt.comp_hasDerivAt s (hd s hs)).unique
      ((B.hasFDerivAt.comp_hasDerivAt s ((prim_deriv hj hs).sub (prim_deriv hg hs))).congr_of_eventuallyEq he')
  have hx : t ∈ closure (Ioo 0 T) := (closure_Ioo hT.ne).symm ▸ ht
  have : NeBot (𝓝[Ioo 0 T] t) := mem_closure_iff_nhdsWithin_neBot.mp hx
  refine tendsto_nhds_unique ((ha t ht).tendsto.mono_left (nhdsWithin_mono t Ioo_subset_Icc_self)) ?_
  exact ((hb t ht).tendsto.mono_left (nhdsWithin_mono t Ioo_subset_Icc_self)).congr'
    (Eventually.mono self_mem_nhdsWithin fun _ h => (he h).symm)

/-- The reduced passive evolution is smooth in time in both components
of the Dirichlet graph. At every time the scalar satisfies the weak
elliptic equation with the actual drift and forcing. -/
theorem smooth_path (h : Domain Ω Γ) (hT : 0 < T)
    (hm : DriftMultiplier M) (ha : ContDiff ℝ ∞ α) (hz : ∀ n, Flat T n Z) :
    Nonempty (SmoothPath T M α Z) := by
  obtain ⟨B,_,hB⟩ := weak_poisson_compact h.isOpen h.bounded
  let D := fun t => α t • M
  let W := fun t => B (Z t)
  have hd : ContDiff ℝ ∞ D := ha.smul contDiff_const
  have hw : ∀ n, Flat T n W := fun n => (hz n).apply (D := fun _ => B) contDiff_const
  obtain ⟨J,_,p,hj⟩ := h.drift_heat one_pos hT W (c_mem (hw 0).base.1)
    D (c_mem hd.continuous.continuousOn) 0
  have hu := fun n => heat_flat h hT hd (hw n) p hj
  have hg := grad_flat h hT hd hw p hj
  obtain ⟨v,hv,hv'⟩ := flat_next hT hu
  obtain ⟨_,_,_,_,_,_,_,hgraph⟩ := heat_step h hT hd hw p hj
  have hc : ContinuousOn J (Icc 0 T) :=
    ((hd.continuous.continuousOn.clm_apply p.continuous).add (hw 0).base.1).congr hj
  refine ⟨⟨p.z,v,grad ∘ p.z,hu,hv,hg,hv',fun t ht => ⟨hgraph t ht,?_⟩⟩⟩
  intro q
  have he := point_pair hT p hc (hg 0).base.1 v (hv 0).base.1 hv' q ht
  obtain ⟨_,hP⟩ := hB (Z t)
  rw [hj t ht,inner_sub_right,inner_add_right] at he
  change ⟪q.val,v t⟫_ℝ = ⟪testGrad Ω q,α t • M (p.z t)⟫_ℝ +
    ⟪testGrad Ω q,B (Z t)⟫_ℝ - ⟪testGrad Ω q,grad (p.z t)⟫_ℝ at he
  rw [real_inner_smul_right,transport_test hm (hgraph t ht),hP.equation] at he
  simp only [Function.comp_apply,inner_add_right,real_inner_smul_right]
  linarith

end SingleControl.Cone.Passive
