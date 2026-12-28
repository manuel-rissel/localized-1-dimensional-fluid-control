module
public import Boundary.GradientSeries
public import Boundary.PositiveApprox
public import Boundary.PositiveLimit
public import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# The positive part of a function with nonpositive boundary data

Add the prescribed smooth lift to interior test approximations of the
homogeneous part. A smooth truncation vanishing below a strictly positive
threshold cuts each approximant off in a neighbourhood of the entire
wall. First close the Dirichlet graph with this truncation fixed. Then
let the threshold decrease to zero, retaining zero derivative at zero.
-/
@[expose] public noncomputable section
namespace LocalizedBoundary
open Set Spatial MeasureTheory Filter
open scoped Topology ContDiff

variable {Ω : Set Plane}
local notation "μ" => volume.restrict Ω

private theorem threshold_test (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {g : Plane → ℝ} (hg : ContDiff ℝ ∞ g) (hw : ∀ x ∈ frontier Ω, g x ≤ 0)
    {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η) (hc : ∃ ε : ℝ, 0 < ε ∧ ∀ t ≤ ε, η t = 0) :
    ∃ v : TestSpace Ω, (∀ᵐ x ∂μ, v.val x = η (g x)) ∧
      ∀ᵐ x ∂μ, testGrad Ω v x = deriv η (g x) • gradient g x := by
  classical
  let p := Ω.indicator (η ∘ g)
  have inside (x : Plane) (hx : x ∈ Ω) : p =ᶠ[𝓝 x] η ∘ g := by
    filter_upwards [ho.eventually_mem hx] with y hy using indicator_of_mem hy _
  have outside (x : Plane) (hx : x ∉ Ω) : p =ᶠ[𝓝 x] 0 := by
    by_cases h : x ∈ closure Ω
    · obtain ⟨ε,hε,hη'⟩ := hc
      have he := (hw x ⟨h,fun hi => hx (interior_subset hi)⟩).trans_lt hε
      filter_upwards [hg.continuous.continuousAt.eventually (gt_mem_nhds he)] with y hy
      by_cases h' : y ∈ Ω
      · exact (indicator_of_mem h' _).trans (hη' _ hy.le)
      · exact indicator_of_notMem h' _
    · filter_upwards [isClosed_closure.isOpen_compl.eventually_mem h] with y hy
      exact indicator_of_notMem (fun hy' => hy (subset_closure hy')) _
  have hp : ContDiff ℝ ∞ p := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases h : x ∈ Ω
    · exact (hη.comp hg).contDiffAt.congr_of_eventuallyEq (inside x h)
    · exact contDiff_const.contDiffAt.congr_of_eventuallyEq (outside x h)
  have hs : tsupport p ⊆ Ω := by
    intro x hx
    by_contra hn
    exact notMem_tsupport_iff_eventuallyEq.mpr (outside x hn) hx
  have hk : HasCompactSupport p :=
    hb.isCompact_closure.of_isClosed_subset (isClosed_tsupport p) (hs.trans subset_closure)
  have hm : MemLp p 2 μ := hp.continuous.memLp_of_hasCompactSupport hk
  have hr : Represents (hm.toLp p) p := ⟨hp,hk,hs,hm.coeFn_toLp.symm⟩
  let v : TestSpace Ω := ⟨hm.toLp p,p,hr⟩
  refine ⟨v,?_,?_⟩
  · filter_upwards [ae_restrict_mem ho.measurableSet,hm.coeFn_toLp] with x hx he
    exact he.trans (inside x hx).self_of_nhds
  · have hrep := (representative_represents v).unique hr
    have hd : ⇑(testGrad Ω v) =ᵐ[μ] gradient p := by
      refine (gradTest_ae Ω _ (representative_represents v).1
        (representative_represents v).2.1).trans ?_
      rw [hrep]
    filter_upwards [ae_restrict_mem ho.measurableSet,hd] with x hx he
    have hc' := (hη.differentiable (by simp) (g x)).hasDerivAt.comp_hasFDerivAt x
      (hg.differentiable (by simp) x).hasFDerivAt
    change testGrad Ω v x = _
    rw [he]
    change gradMap (fderiv ℝ p x) = deriv η (g x) • gradMap (fderiv ℝ g x)
    rw [(inside x hx).fderiv_eq (𝕜 := ℝ),hc'.fderiv,map_smul]

private def cut (k : ℕ) : Scalar Ω → Scalar Ω :=
  (positiveApprox_lipschitz k).compLp (positiveApprox_zero k)

private theorem cut_ae (k : ℕ) (u : Scalar Ω) :
    ∀ᵐ x ∂μ, cut k u x = positiveApprox k (u x) :=
  (positiveApprox_lipschitz k).coeFn_compLp (positiveApprox_zero k) u

private theorem derivative_bound (k : ℕ) (u : Scalar Ω) :
    ∀ᵐ x ∂μ, ‖deriv (positiveApprox k) (u x)‖ ≤ 1 := by
  filter_upwards with x
  obtain ⟨h₁,h₂⟩ := positiveApprox_deriv k (u x)
  exact (Real.norm_of_nonneg h₁).trans_le h₂

private theorem derivative_measurable (k : ℕ) (u : Scalar Ω) :
    AEStronglyMeasurable (fun x => deriv (positiveApprox k) (u x)) μ :=
  ((positiveApprox_smooth k).continuous_deriv (by simp)).comp_aestronglyMeasurable
    (Lp.aestronglyMeasurable u)

private theorem test_composition (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f) (hw : ∀ x ∈ frontier Ω, f x ≤ 0)
    (q : TestSpace Ω) {u : Scalar Ω} {Y : H Ω}
    (hu : ∀ᵐ x ∂μ, u x = q.val x + f x)
    (hY : ∀ᵐ x ∂μ, Y x = testGrad Ω q x + gradient f x) (k : ℕ) :
    ∃ D : H Ω, DirichletGraph (cut k u) D ∧
      ∀ᵐ x ∂μ, D x = deriv (positiveApprox k) (u x) • Y x := by
  obtain ⟨hq,hk,hs,he⟩ := representative_represents q
  let g := representative Ω q + f
  have hg (x : Plane) (hx : x ∈ frontier Ω) : g x ≤ 0 := by
    have hout : x ∉ Ω := fun h => hx.2 (ho.interior_eq.symm ▸ h)
    simpa only [g,Pi.add_apply,image_eq_zero_of_notMem_tsupport (mt (@hs x) hout),zero_add]
      using hw x hx
  obtain ⟨v,hv,hd⟩ := threshold_test (g := g) ho hb (hq.add hf) hg
    (positiveApprox_smooth k) (positiveApprox_cutoff k)
  have h : ∀ᵐ x ∂μ, g x = u x := by
    filter_upwards [hu,he] with x hx hx' using (congrArg (· + f x) hx').trans hx.symm
  have eq : v.val = cut k u := by
    apply Lp.ext
    filter_upwards [h,hv,cut_ae k u] with x hx hv' ha using
      hv'.trans ((congrArg (positiveApprox k) hx).trans ha.symm)
  refine ⟨testGrad Ω v,eq ▸ (show DirichletGraph v.val (testGrad Ω v) from
    ⟨fun _ => v,tendsto_const_nhds,tendsto_const_nhds⟩),?_⟩
  have hq' : ⇑(testGrad Ω q) =ᵐ[μ] gradient (representative Ω q) :=
    gradTest_ae Ω _ hq hk
  filter_upwards [hd,h,hY,hq'] with x hx he' hY' hq''
  have hg' : gradient g x = gradient (representative Ω q) x + gradient f x := by
    change gradMap (fderiv ℝ (representative Ω q + f) x) = _
    rw [fderiv_add (hq.differentiable (by simp) x) (hf.differentiable (by simp) x),map_add]
    rfl
  exact hx.trans (by rw [he',hg',hY',hq''])

private theorem cut_graph (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {r : Scalar Ω} {G : H Ω} (hr : DirichletGraph r G)
    {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f) (hw : ∀ x ∈ frontier Ω, f x ≤ 0)
    {z : Scalar Ω} {W : H Ω} (hz : ∀ᵐ x ∂μ, z x = r x + f x)
    (hW : ∀ᵐ x ∂μ, W x = G x + gradient f x) (k : ℕ) :
    ∃ P : H Ω, DirichletGraph (cut k z) P ∧
      ∀ᵐ x ∂μ, P x = deriv (positiveApprox k) (z x) • W x := by
  obtain ⟨q,hq,hG⟩ := hr
  let u (n : ℕ) := (q n).val - r + z
  let Y (n : ℕ) := testGrad Ω (q n) - G + W
  have hu : Tendsto u atTop (𝓝 z) := by
    simpa only [sub_self,zero_add] using
      (hq.sub (tendsto_const_nhds (x := r))).add (tendsto_const_nhds (x := z))
  have hY : Tendsto Y atTop (𝓝 W) := by
    simpa only [sub_self,zero_add] using
      (hG.sub (tendsto_const_nhds (x := G))).add (tendsto_const_nhds (x := W))
  have hau (n : ℕ) : ∀ᵐ x ∂μ, u n x = (q n).val x + f x := by
    filter_upwards [Lp.coeFn_add ((q n).val-r) z,Lp.coeFn_sub (q n).val r,hz] with x h₁ h₂ h₃
    unfold u
    rw [h₁,Pi.add_apply,h₂,Pi.sub_apply,h₃,← add_assoc,sub_add_cancel]
  have haY (n : ℕ) : ∀ᵐ x ∂μ, Y n x = testGrad Ω (q n) x + gradient f x := by
    filter_upwards [Lp.coeFn_add (testGrad Ω (q n)-G) W,Lp.coeFn_sub (testGrad Ω (q n)) G,hW]
      with x h₁ h₂ h₃
    unfold Y
    rw [h₁,Pi.add_apply,h₂,Pi.sub_apply,h₃,← add_assoc,sub_add_cancel]
  choose D hD hd using fun n => test_composition ho hb hf hw (q n) (hau n) (haY n) k
  obtain ⟨P,hP⟩ := bounded_smul_exists (W := W) (derivative_measurable k z) (derivative_bound k z)
  obtain ⟨j,hj,he⟩ := (tendstoInMeasure_of_tendsto_Lp hu).exists_seq_tendsto_ae
  have ht : Tendsto (D ∘ j) atTop (𝓝 P) := by
    refine bounded_smul_limit (hY.comp hj.tendsto_atTop) (fun n => derivative_bound k (u (j n)))
      ?_ hP (fun n => hd (j n)) (fun n => derivative_measurable k (u (j n)))
    filter_upwards [he] with x hx
    exact (((positiveApprox_smooth k).continuous_deriv (by simp)).tendsto _).comp hx
  have hc : Continuous (cut k (Ω := Ω)) :=
    (positiveApprox_lipschitz k).continuous_compLp (positiveApprox_zero k)
  exact ⟨P,(DirichletGraph.isClosed Ω).mem_of_tendsto
    (((hc.tendsto z).comp (hu.comp hj.tendsto_atTop)).prodMk_nhds ht)
      (Eventually.of_forall fun n => hD (j n)),hP⟩

private theorem cut_limit (z : Scalar Ω) :
    Tendsto (fun k => cut k z) atTop (𝓝 (Lp.posPart z)) := by
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
  refine tendsto_Lp_of_tendsto_ae_of_ae_norm_le (by norm_num) (by norm_num)
    (fun k => Lp.aestronglyMeasurable (cut k z)) (Lp.memLp (Lp.posPart z)) (Lp.memLp z) ?_ ?_
  · intro k
    filter_upwards [cut_ae k z] with x hx
    rw [hx]
    simpa only [positiveApprox_zero,dist_zero_right,NNReal.coe_one,one_mul] using
      (positiveApprox_lipschitz k).dist_le_mul (z x) 0
  · filter_upwards [ae_all_iff.mpr (fun k => cut_ae k z),Lp.coeFn_posPart z] with x hx hy
    simp only [hx,hy]
    exact positiveApprox_tendsto _

/-- An ambient lift nonpositive on the wall leaves the positive part
in the zero-trace space, with gradient restricted to the positivity set. -/
theorem positive_graph (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {r : Scalar Ω} {G : H Ω} (hr : DirichletGraph r G)
    {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f) (hw : ∀ x ∈ frontier Ω, f x ≤ 0)
    {z : Scalar Ω} {W : H Ω} (hz : ∀ᵐ x ∂μ, z x = r x + f x)
    (hW : ∀ᵐ x ∂μ, W x = G x + gradient f x) :
    ∃ P : H Ω, DirichletGraph (Lp.posPart z) P ∧
      ∀ᵐ x ∂μ, P x = if 0 < z x then W x else 0 := by
  let a := fun x => if 0 < z x then (1:ℝ) else 0
  have hm : AEStronglyMeasurable a μ :=
    (measurable_const.ite (measurableSet_lt measurable_const
      (Lp.stronglyMeasurable z).measurable) measurable_const).aestronglyMeasurable
  have ha : ∀ᵐ x ∂μ, ‖a x‖ ≤ 1 := by
    filter_upwards with x
    unfold a
    split <;> simp
  obtain ⟨P,hP⟩ := bounded_smul_exists (W := W) hm ha
  choose Y hY hy using cut_graph ho hb hr hf hw hz hW
  have ht : Tendsto Y atTop (𝓝 P) :=
    bounded_smul_limit (U := fun _ => W) tendsto_const_nhds (fun k => derivative_bound k z)
      (Eventually.of_forall fun x => positiveApprox_deriv_tendsto (z x)) hP hy
      (fun k => derivative_measurable k z)
  refine ⟨P,(DirichletGraph.isClosed Ω).mem_of_tendsto
    ((cut_limit z).prodMk_nhds ht) (Eventually.of_forall hY),?_⟩
  filter_upwards [hP] with x hx
  rw [hx]
  simp [a,ite_smul]

end LocalizedBoundary
