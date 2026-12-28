module
public import SingleControl.EndpointRankVolterra
public import Boundary.ScalarProduct

/-! # The two bounded drift operators in the linearization

The first uses the L∞ estimate for reconstructed velocity. For the second
we only need the continuous L⁴ embeddings of the Dirichlet primitive and
of the reconstructed velocity. Their continuity follows by closed graph.
-/

@[expose] public noncomputable section
namespace SingleControl.EndpointRank
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology ENNReal

variable {Ω Γ : Set Plane} {ν T : ℝ} {x y : Scalar Ω}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)
local notation "μ" => volume.restrict Ω

private theorem into_fourth {X E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (A : X →L[ℝ] Lp E 2 μ) (hm : ∀ u, MemLp ⇑(A u) 4 μ) :
    ∃ B : X →L[ℝ] Lp E 4 μ, ∀ u, ⇑(B u) =ᵐ[μ] ⇑(A u) := by
  let f (u : X) := (hm u).toLp (A u)
  have hf (u : X) : ⇑(f u) =ᵐ[μ] ⇑(A u) := (hm u).coeFn_toLp
  let L : X →ₗ[ℝ] Lp E 4 μ := {
    toFun := f
    map_add' := by
      intro u v
      apply Lp.ext
      exact (hf (u+v)).trans (by
        rw [map_add]
        exact (Lp.coeFn_add _ _).trans (((hf u).symm.add (hf v).symm).trans
          (Lp.coeFn_add _ _).symm))
    map_smul' := by
      intro c u
      apply Lp.ext
      exact (hf (c • u)).trans (by
        rw [map_smul]
        exact (Lp.coeFn_smul _ _).trans (((hf u).symm.const_smul c).trans
          (Lp.coeFn_smul c _).symm)) }
  refine ⟨ContinuousLinearMap.ofSeqClosedGraph (g := L) ?_,hf⟩
  intro u v w hu hw
  obtain ⟨i,hi,ha⟩ := (tendstoInMeasure_of_tendsto_Lp
    ((A.continuous.tendsto _).comp hu)).exists_seq_tendsto_ae
  obtain ⟨j,hj,hb⟩ := (tendstoInMeasure_of_tendsto_Lp
    (hw.comp hi.tendsto_atTop)).exists_seq_tendsto_ae
  apply Lp.ext
  filter_upwards [ha,hb,ae_all_iff.mpr (fun n => hf (u n)),hf v] with t h₁ h₂ h₃ h₄
  exact (tendsto_nhds_unique h₂ ((h₁.comp hj.tendsto_atTop).congr'
    (Eventually.of_forall fun n => (h₃ (i (j n))).symm))).trans h₄.symm

abbrev Multiplier (Ω : Set Plane) := H Ω →L[ℝ] Scalar Ω →L[ℝ] H Ω

structure Products (dom : Domain Ω Γ) where
  M : Multiplier Ω
  N : Multiplier Ω
  right : ∀ {z : Scalar Ω} {G : H Ω}, DirichletGraph z G → ∀ v : Scalar Ω,
    ∀ᵐ x ∂μ, M G v x = v x • val Ω (reconstruction dom.curl_bijective z) x
  left : ∀ {z : Scalar Ω} {G : H Ω}, DirichletGraph z G → ∀ v : Scalar Ω,
    ∀ᵐ x ∂μ, N G v x = z x • val Ω (reconstruction dom.curl_bijective v) x

theorem products (dom : Domain Ω Γ) : Nonempty (Products dom) := by
  obtain ⟨M,hm⟩ := dom.curl_multiplier
  obtain ⟨P,Q,hP,hQ⟩ := primitive_operator dom
  obtain ⟨A,hA⟩ := into_fourth P (fun x => (hQ x).memLp)
  obtain ⟨K,⟨l⟩⟩ := dom.velocity_interpolation
  let V := (val Ω).comp (reconstruction dom.curl_bijective).toContinuousLinearMap
  have hv (z : Scalar Ω) : MemLp ⇑(V z) 4 μ := by
    apply (integrable_norm_rpow_iff (Lp.aestronglyMeasurable _) (by norm_num)
      (by norm_num)).mp
    simpa [IntegrableOn,V] using l.integrable (reconstruction dom.curl_bijective z)
  obtain ⟨B,hB⟩ := into_fourth V hv
  let : ENNReal.HolderTriple 4 4 2 := by
    constructor
    rw [← ENNReal.ofReal_toReal (show (4:ℝ≥0∞)⁻¹ + 4⁻¹ ≠ ∞ by finiteness),
      ← ENNReal.ofReal_toReal (show (2:ℝ≥0∞)⁻¹ ≠ ∞ by finiteness),
      ENNReal.toReal_add (by finiteness) (by finiteness)]
    norm_num
  let S : ℝ →L[ℝ] Vec →L[ℝ] Vec := ContinuousLinearMap.lsmul ℝ ℝ
  let N : Multiplier Ω := ((ContinuousLinearMap.compL ℝ _ _ _).flip B).comp
    ((S.holderL μ 4 4 2).comp A)
  refine ⟨M,N,hm,?_⟩
  intro z G hg v
  filter_upwards [S.coeFn_holder (r := 2) (A G) (B v),hA G,hB v] with t he ha hb
  exact he.trans (by rw [ha,hb,hP hg]; rfl)

/-- Lift a spatial gradient multiplier to a continuous linear map of time classes. -/
def lift (T : ℝ) (M : Multiplier Ω) : Flux Ω T →L[ℝ] Drift Ω T :=
  M.compLpL 2 (volume.restrict (Icc (0:ℝ) T))

theorem lift_act_ae (hT : 0 < T) (M : Multiplier Ω) (G : Flux Ω T) (u : Curl Ω T) :
    ∀ᵐ t ∂τ, ∀ ht : t ∈ Icc (0:ℝ) T, act hT (lift T M G) u t = M (G t) (u ⟨t,ht⟩) := by
  have hd : ⇑(lift T M G) =ᵐ[τ] fun t => M (G t) := M.coeFn_compLpL G
  filter_upwards [act_ae hT (lift T M G) u,hd] with t h h'
  intro ht
  rw [h ht,h']

theorem Products.commute {dom : Domain Ω Γ} (p : Products dom)
    {z w : Scalar Ω} {G V : H Ω} (hz : DirichletGraph z G) (hw : DirichletGraph w V) :
    p.M G w = p.N V z := by
  apply Lp.ext
  filter_upwards [p.right hz w,p.left hw z] with t ht hu using ht.trans hu.symm

theorem Products.exchange {dom : Domain Ω Γ} (p : Products dom) (hT : 0 < T)
    {F J : Flux Ω T} {s r : State Ω T} (hs : Heat ν x F s) (hr : Heat ν y J r) :
    act hT (lift T p.M s.2) r.1 = act hT (lift T p.N r.2) s.1 := by
  apply Lp.ext
  filter_upwards [hs.gradient,hr.gradient,ae_restrict_mem measurableSet_Icc,
    lift_act_ae hT p.M s.2 r.1,lift_act_ae hT p.N r.2 s.1] with t hg hk ht hm hn
  exact (hm ht).trans ((p.commute (hg ht) (hk ht)).trans (hn ht).symm)

end SingleControl.EndpointRank
