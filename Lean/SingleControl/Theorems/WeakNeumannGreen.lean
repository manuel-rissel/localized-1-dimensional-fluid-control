module
public import SingleControl.Theorems.WeakNeumannTrace

/-! # Green's formula for two arbitrary scalar H¹ functions -/

@[expose] public noncomputable section
namespace SingleControl.Theorems.WeakNeumann
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SobolevSpace SobolevSpace.GraphSpace Planar.Interior
open scoped Sobolev Topology InnerProductSpace ContDiff

variable {Ω Γ : Set Plane} {dom : Domain Ω Γ} {G : WallGeometry Ω}
  {B : H¹(region Ω) →L[ℝ] WallL2} {z w : H¹(region Ω)} {φ ψ : Plane → ℝ}

def weight (G : WallGeometry Ω) (i : Fin 2) (t : WallParameter) :=
  Transit.area (axis i) (deriv G.γ t.val)

theorem weight_continuous (G : WallGeometry Ω) (i : Fin 2) : Continuous (weight G i) := by
  have h : Continuous (fun t : WallParameter => deriv G.γ t.val) :=
    (G.regular.continuous_deriv le_rfl).comp continuous_subtype_val
  exact (continuous_const.mul h.snd).sub (h.fst.mul continuous_const)

theorem weighted_mem {f : WallParameter → ℝ} (h : Continuous f) (a : WallL2) :
    MemLp (fun t => f t * a t) 2 angularMeasure := by
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn h.continuousOn
  refine MemLp.of_le_mul (Lp.memLp a) (h.aestronglyMeasurable.mul (Lp.aestronglyMeasurable a))
    (c := C) (Eventually.of_forall fun t => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hC t (mem_univ _)) (norm_nonneg _)

theorem weighted_continuous {f : WallParameter → ℝ} (h : Continuous f) (a : WallL2) :
    Continuous (fun b : WallL2 => ∫ t, f t * a t * b t ∂angularMeasure) := by
  have hw := weighted_mem h a
  have hc : Continuous (fun b : WallL2 => ⟪b,hw.toLp _⟫_ℝ) :=
    continuous_id.inner continuous_const
  refine hc.congr fun b => ?_
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hw.coeFn_toLp] with t ht
  rw [Real.inner_apply,ht,mul_comm]

theorem smooth_induction (dom : Domain Ω Γ) {f g : H¹(region Ω) → ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (h : ∀ {z φ}, Restricts dom z φ → f z = g z) (z : H¹(region Ω)) : f z = g z := by
  obtain ⟨v,hv,he⟩ := approximation dom z
  refine tendsto_nhds_unique ((hf.tendsto _).comp hv)
    (((hg.tendsto _).comp hv).congr fun n => ?_)
  obtain ⟨_,hn⟩ := he n
  exact (h hn).symm

private theorem smooth_parts (hG : WallFlux Ω G.γ) (hB : IsTrace dom G B)
    (hz : Restricts dom z φ) (hw : Restricts dom w ψ) (i : Fin 2) :
    ⟪base dom w,diff dom i z⟫_ℝ + ⟪diff dom i w,base dom z⟫_ℝ =
      ∫ t, weight G i t * B z t * B w t ∂angularMeasure := by
  let X : Plane → Plane := fun x => (φ * ψ) x • axis i
  have hs : ContDiff ℝ ∞ X := (hz.smooth.mul hw.smooth).smul contDiff_const
  have hd (x : Plane) : Green.div X x =
      fderiv ℝ φ x (axis i) * ψ x + φ x * fderiv ℝ ψ x (axis i) := by
    have hd := (((hz.smooth.differentiable (by simp) x).hasFDerivAt.mul
      (hw.smooth.differentiable (by simp) x).hasFDerivAt).smul_const (axis i)).fderiv
    unfold Green.div X
    rw [hd]
    fin_cases i <;> simp [axis] <;> ring
  have hi (a b : Scalar Ω) : Integrable (fun x => ⟪a x,b x⟫_ℝ) (volume.restrict Ω) := by
    simp only [Real.inner_apply]
    exact (Lp.memLp a).integrable_mul (Lp.memLp b)
  rw [L2.inner_def,L2.inner_def,← integral_add (hi _ _) (hi _ _)]
  refine Eq.trans ?_ ((hG X hs).trans ?_)
  · apply integral_congr_ae
    filter_upwards [hz.value,hw.value,hz.derivative i,hw.derivative i] with x h₁ h₂ h₃ h₄
    rw [Real.inner_apply,Real.inner_apply,h₁,h₂,h₃,h₄,hd]
    ring
  apply integral_congr_ae
  filter_upwards [hB hz,hB hw] with t ht ht'
  rw [ht,ht']
  simp only [Function.comp_apply,point,weight,X,Pi.mul_apply,Transit.area,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

theorem IsTrace.green (hB : IsTrace dom G B) (hG : WallFlux Ω G.γ)
    (i : Fin 2) (z w : H¹(region Ω)) :
    ⟪base dom w,diff dom i z⟫_ℝ + ⟪diff dom i w,base dom z⟫_ℝ =
      ∫ t, weight G i t * B z t * B w t ∂angularMeasure := by
  have he (u) : Continuous (fun v => ∫ t, weight G i t * B u t * B v t ∂angularMeasure) :=
    (weighted_continuous (weight_continuous G i) _).comp B.continuous
  refine smooth_induction dom (f := fun v => ⟪base dom v,diff dom i z⟫_ℝ +
    ⟪diff dom i v,base dom z⟫_ℝ)
    (((base dom).continuous.inner continuous_const).add
      ((diff dom i).continuous.inner continuous_const)) (he z) ?_ w
  intro v ψ hv
  have hc : Continuous (fun r => ∫ t, weight G i t * B r t * B v t ∂angularMeasure) := by
    refine (he v).congr fun r => integral_congr_ae (Eventually.of_forall fun _ => ?_)
    ring
  refine smooth_induction dom (f := fun r => ⟪base dom v,diff dom i r⟫_ℝ +
    ⟪diff dom i v,base dom r⟫_ℝ)
    ((continuous_const.inner (diff dom i).continuous).add
      (continuous_const.inner (base dom).continuous)) hc ?_ z
  exact fun h => smooth_parts hG hB h hv i

end SingleControl.Theorems.WeakNeumann
