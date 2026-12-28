module
public import SingleControl.DriftCompareProduct

/-! # Comparison for prescribed solenoidal transport

The scalar source need only be nonpositive on the set of positive excess.
All test gradients come from the zero-trace positive part. The drift may
therefore have an arbitrary normal component on the boundary.
-/

@[expose] public noncomputable section
namespace SingleControl.DriftCompare
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane} {dom : Domain Ω Γ} {ν T : ℝ}
  {D : ℝ → H Ω} {z : Scalar Ω} {G : H Ω}
local notation "μ" => volume.restrict Ω
local notation "τ" => volume.restrict (Icc (0:ℝ) T)

open Wall.Kinetic Planar.FreeControl

private theorem positive_cancel {P A u : H Ω}
    (hc : ∀ (v : Scalar Ω) (Q B : H Ω), DirichletGraph v Q → Product v u B → ⟪Q,B⟫_ℝ = 0)
    (hp : DirichletGraph (Lp.posPart z) P)
    (he : ∀ᵐ x ∂μ, P x = if 0 < z x then G x else 0) (ha : Product z u A) :
    ⟪P,A⟫_ℝ = 0 := by
  let s := {x | 0 < z x}
  have hs : MeasurableSet s := measurableSet_lt measurable_const (Lp.stronglyMeasurable z).measurable
  let B := ((Lp.memLp A).indicator hs).toLp _
  have hb : ⇑B =ᵐ[μ] s.indicator (⇑A) := ((Lp.memLp A).indicator hs).coeFn_toLp
  have hb' : Product (Lp.posPart z) u B := by
    filter_upwards [hb,ha,Lp.coeFn_posPart z] with x h₁ h₂ h₃
    rw [h₁,h₃,Set.indicator]
    by_cases hx : 0 < z x
    · rw [ite_eq_left (show x ∈ s from hx),max_eq_left hx.le,h₂]
    rw [ite_eq_right (show x ∉ s from hx),max_eq_right (le_of_not_gt hx),zero_smul]
  refine Eq.trans ?_ (hc _ _ _ hp hb')
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hb,he] with x h₁ h₂
  simp only [h₁,h₂,Set.indicator,s,mem_ofPred_eq]
  split <;> simp

private theorem positive_source {b : Scalar Ω}
    (h : ∀ᵐ x ∂μ, 0 < z x → b x ≤ 0) : ⟪Lp.posPart z,b⟫_ℝ ≤ 0 := by
  rw [L2.inner_def]
  apply integral_nonpos_of_ae
  filter_upwards [h,Lp.coeFn_posPart z] with x hx he
  rw [Real.inner_apply,he]
  by_cases hz : 0 < z x
  · exact mul_nonpos_of_nonneg_of_nonpos (le_max_right _ _) (hx hz)
  simp [max_eq_right (le_of_not_gt hz)]

private theorem positive_test {A u : H Ω} {b : Scalar Ω} (dom : Domain Ω Γ)
    (hν : 0 ≤ ν) (hz : Interior z G) (ht : NonpositiveTrace z)
    (hc : ∀ (v : Scalar Ω) (Q B : H Ω), DirichletGraph v Q → Product v u B → ⟪Q,B⟫_ℝ = 0)
    (ha : Product z u A) (hs : ∀ᵐ x ∂μ, 0 < z x → b x ≤ 0) :
    ∃ P : H Ω, DirichletGraph (Lp.posPart z) P ∧ ‖P‖ ≤ ‖G‖ ∧
      ⟪P,A - ν • G + sourceMap dom b⟫_ℝ ≤ 0 := by
  obtain ⟨P,hp⟩ := ht
  have he := positive_gradient dom.isOpen hz hp
  refine ⟨P,hp,Lp.norm_le_norm_of_ae_le ?_,?_⟩
  · filter_upwards [he] with x hx
    rw [hx]
    split <;> simp
  rw [inner_add_right,source_graph dom hp,inner_sub_right,real_inner_smul_right,
    positive_cancel hc hp he ha]
  refine add_nonpos (sub_nonpos.mpr (mul_nonneg hν ?_)) (positive_source hs)
  rw [L2.inner_def]
  apply integral_nonneg_of_ae
  filter_upwards [he] with x hx
  rw [hx]
  split
  · exact real_inner_self_nonneg
  simp

variable {w b : ℝ → Scalar Ω} {W B : ℝ → H Ω}

/-- Weak equation with scalar source b. Its distributional action on
a test is the time integral of the gradient pairing plus the source pairing. -/
def Equation (ν T : ℝ) (D : ℝ → H Ω) (w : ℝ → Scalar Ω) (W : ℝ → H Ω)
    (b : ℝ → Scalar Ω) : Prop :=
  ∃ B : ℝ → H Ω,
    (∀ᵐ t ∂volume.restrict (Icc (0:ℝ) T), Product (w t) (D t) (B t)) ∧
    ∀ q : TestSpace Ω, ∀ t ∈ Icc 0 T, ⟪q.val,w t - w 0⟫_ℝ =
      ∫ s in (0:ℝ)..t, (⟪testGrad Ω q,B s - ν • W s⟫_ℝ + ⟪q.val,b s⟫_ℝ)

private theorem to_flux (dom : Domain Ω Γ) (hb : MemLp b 2 τ) (hB : MemLp B 2 τ)
    (hW : MemLp W 2 τ) (he : ∀ q : TestSpace Ω, ∀ t ∈ Icc 0 T, ⟪q.val,w t - w 0⟫_ℝ =
      ∫ s in (0:ℝ)..t, (⟪testGrad Ω q,B s - ν • W s⟫_ℝ + ⟪q.val,b s⟫_ℝ)) :
    let A := fun s => B s - ν • W s + sourceMap dom (b s)
    MemLp A 2 τ ∧ WeakFlux T w A := by
  intro A
  have hA : MemLp A 2 τ :=
    (hB.sub (hW.const_smul ν)).add ((sourceMap dom).comp_memLp' hb)
  refine ⟨hA,?_⟩
  intro q t ht
  have hi : IntervalIntegrable A volume 0 t := by
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le (f := A) ht.1 (enorm_ne_top (x := A 0))).mpr
    exact IntegrableOn.mono_set (hA.integrable (by norm_num)) (Icc_subset_Icc_right ht.2)
  rw [he q t ht]
  refine Eq.trans ?_ ((innerSL ℝ (testGrad Ω q)).intervalIntegral_comp_comm hi)
  apply intervalIntegral.integral_congr
  intro s _
  change _ = ⟪testGrad Ω q,B s - ν • W s + sourceMap dom (b s)⟫_ℝ
  rw [inner_add_right,source_pair]

/-- Comparison for both classes of drift at every time in the interval. -/
theorem comparison (dom : Domain Ω Γ) (hν : 0 ≤ ν) (hd : Admissible T D)
    (hw : ContinuousOn w (Icc 0 T)) (hW : MemLp W 2 τ)
    (hg : ∀ᵐ t ∂τ, Interior (w t) (W t)) (hb : MemLp b 2 τ)
    (he : Equation ν T D w W b) (hi : ∀ᵐ x ∂μ, w 0 x ≤ 0)
    (ht : ∀ᵐ t ∂τ, NonpositiveTrace (w t))
    (hs : ∀ᵐ t ∂τ, ∀ᵐ x ∂μ, 0 < w t x → b t x ≤ 0) :
    ∀ t ∈ Icc 0 T, ∀ᵐ x ∂μ, w t x ≤ 0 := by
  obtain ⟨B,hp,he'⟩ := he
  have hB := hd.regular.product_mem dom hw hW hg hp
  obtain ⟨hA,hflux⟩ := to_flux dom hb hB hW he'
  intro t h
  have hl : Icc (0:ℝ) t ⊆ Icc 0 T := Icc_subset_Icc_right h.2
  have hμ := Measure.restrict_mono_set volume hl
  have hf : WeakFlux t w (fun s => B s - ν • W s + sourceMap dom (b s)) :=
    fun q r hr => hflux q r (hl hr)
  refine hf.nonpositive h.1 (hw.mono hl) (hA.mono_measure hμ) (hW.mono_measure hμ) ?_ hi
  apply ae_restrict_of_ae_restrict_of_subset hl
  filter_upwards [hg,ht,hd.cancellation dom,hp,hs] with s h₁ h₂ h₃ h₄ h₅
  exact positive_test dom hν h₁ h₂ h₃ h₄ h₅

end SingleControl.DriftCompare
