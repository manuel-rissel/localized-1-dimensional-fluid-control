module
public import Boundary.TubeProfile
public import SingleControl.AppendixWallBarrierTesting
public import Boundary.MultiplierNorm

/-!
# The equation of a general comparison profile

Generalizes the argument of `Boundary.TubeEquation` to arbitrary smooth spatial profiles.

The adjoint of the drift multiplier pairs its velocity with the gradient
of the profile. This gives a square-integrable residual in space and
time without choosing a jointly measurable velocity representative.
-/

@[expose] public noncomputable section
namespace SingleControl.AppendixWall
open Set LocalizedBoundary LocalizedBoundary.Spatial MeasureTheory Filter
open scoped InnerProductSpace ContDiff

variable {Ω Γ : Set Plane} {S : ℝ}
local notation "τ" => volume.restrict (Icc (0:ℝ) S)

private theorem adjoint_value (D : Scalar Ω →L[ℝ] H Ω) (G U : H Ω)
    (hu : ∀ f : Scalar Ω, ∀ᵐ x ∂volume.restrict Ω, D f x = f x • U x) :
    ∀ᵐ x ∂volume.restrict Ω, ContinuousLinearMap.adjoint D G x = ⟪G x,U x⟫_ℝ := by
  let f (x : Plane) := ⟪G x,U x⟫_ℝ
  have hf : MemLp f 2 (volume.restrict Ω) := by
    refine (Lp.memLp G).of_le_mul (c := ‖D‖)
      ((Lp.aestronglyMeasurable G).inner (Lp.aestronglyMeasurable U)) ?_
    filter_upwards [multiplier_norm D U hu] with x hx
    exact (norm_inner_le_norm (G x) (U x)).trans
      ((mul_le_mul_of_nonneg_left hx (norm_nonneg _)).trans_eq (mul_comm _ _))
  have he : ContinuousLinearMap.adjoint D G = hf.toLp f := by
    apply ext_inner_right ℝ
    intro v
    rw [ContinuousLinearMap.adjoint_inner_left,L2.inner_def,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hu v,hf.coeFn_toLp] with x hx he
    rw [hx,real_inner_smul_right,he,Real.inner_apply,mul_comm]
  rw [he]
  exact hf.coeFn_toLp

private theorem adjoint_mem {D : ℝ → Scalar Ω →L[ℝ] H Ω} {G : ℝ → H Ω}
    (hm : MemLp D 2 τ) (hg : ContinuousOn G (Icc 0 S)) :
    MemLp (fun t => ContinuousLinearMap.adjoint (D t) (G t)) 2 τ := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  have hc : Continuous (fun p : (Scalar Ω →L[ℝ] H Ω) × H Ω =>
      ContinuousLinearMap.adjoint p.1 p.2) :=
    (ContinuousLinearMap.adjoint.continuous.comp continuous_fst).clm_apply continuous_snd
  refine hm.of_le_mul (c := C) (hc.comp_aestronglyMeasurable
    (hm.aestronglyMeasurable.prodMk (hg.aestronglyMeasurable measurableSet_Icc))) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  apply ((ContinuousLinearMap.adjoint (D t)).le_opNorm (G t)).trans
  rw [ContinuousLinearMap.adjoint.norm_map,mul_comm C]
  exact mul_le_mul_of_nonneg_left (hC t ht) (norm_nonneg _)

private theorem pair_primitive {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (u : E) {B : ℝ → E} (hb : MemLp B 2 τ) {t : ℝ} (ht : t ∈ Icc 0 S) :
    ⟪u,∫ s in (0:ℝ)..t, B s⟫_ℝ = ∫ s in (0:ℝ)..t, ⟪u,B s⟫_ℝ := by
  have hi : IntervalIntegrable B volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      (IntegrableOn.mono_set (hb.integrable (by norm_num)) (Icc_subset_Icc_right ht.2))
  exact ((innerSL ℝ u).intervalIntegral_comp_comm hi).symm

theorem smooth_equation (dom : Domain Ω Γ) {κ : ℝ} {f : ℝ → Plane → ℝ}
    (hf : ∀ t, ContDiff ℝ ∞ (f t))
    {D : ℝ → Scalar Ω →L[ℝ] H Ω} (hm : MemLp D 2 τ)
    (hd : ∀ᵐ t ∂τ, DriftMultiplier (D t)) {Q : ℝ → Scalar Ω} {G : ℝ → H Ω}
    {L A : ℝ → Scalar Ω} (hc : ContinuousOn Q (Icc 0 S)) (hg : ContinuousOn G (Icc 0 S))
    (hl : ContinuousOn L (Icc 0 S)) (ha : MemLp A 2 τ)
    (hdata : ∀ t ∈ Icc 0 S, ∀ᵐ x ∂volume.restrict Ω,
      Q t x = f t x ∧
      G t x = gradient (f t) x ∧
      L t x = divergence (gradient (f t)) x)
    (he : ∀ t ∈ Icc 0 S, Q t - Q 0 = ∫ s in (0:ℝ)..t, A s) :
    ∃ R : ℝ → Scalar Ω, MemLp R 2 τ ∧
      (∀ q : TestSpace Ω, ∀ t ∈ Icc 0 S, ⟪q.val,Q t - Q 0⟫_ℝ =
        ⟪testGrad Ω q, ∫ s in (0:ℝ)..t, D s (Q s) - κ • G s⟫_ℝ +
        ⟪q.val, ∫ s in (0:ℝ)..t, R s⟫_ℝ) ∧
      ∀ᵐ t ∂τ, ∀ U : H Ω, (∀ f : Scalar Ω, ∀ᵐ x ∂volume.restrict Ω, D t f x = f x • U x) →
        ∀ᵐ x ∂volume.restrict Ω, R t x = A t x + ⟪G t x,U x⟫_ℝ - κ * L t x := by
  let J (s : ℝ) := ContinuousLinearMap.adjoint (D s) (G s)
  let R (s : ℝ) := A s + J s - κ • L s
  let B (s : ℝ) := D s (Q s) - κ • G s
  have hl' : MemLp L 2 τ :=
    (memLp_two_iff_integrable_sq_norm (hl.aestronglyMeasurable measurableSet_Icc)).mpr
      (hl.norm.pow 2).integrableOn_Icc
  have hg' : MemLp G 2 τ :=
    (memLp_two_iff_integrable_sq_norm (hg.aestronglyMeasurable measurableSet_Icc)).mpr
      (hg.norm.pow 2).integrableOn_Icc
  have hR : MemLp R 2 τ := (ha.add (adjoint_mem hm hg)).sub (hl'.const_smul κ)
  have hB : MemLp B 2 τ := (drift_memLp hm hc).sub (hg'.const_smul κ)
  refine ⟨R,hR,?_,Eventually.of_forall fun t U hu => ?_⟩
  · intro q t ht
    have hi {f : ℝ → ℝ} (h : MemLp f 2 τ) : IntervalIntegrable f volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        (IntegrableOn.mono_set (h.integrable (by norm_num)) (Icc_subset_Icc_right ht.2))
    rw [he t ht,pair_primitive _ ha ht,pair_primitive _ hB ht,pair_primitive _ hR ht,
      ← intervalIntegral.integral_add (hi (hB.const_inner (testGrad Ω q))) (hi (hR.const_inner q.val))]
    apply intervalIntegral.integral_congr_ae_restrict
    rw [uIoc_of_le ht.1]
    have sub : Ioc (0:ℝ) t ⊆ Icc 0 S := Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
    filter_upwards [ae_restrict_of_ae_restrict_of_subset sub hd,
      ae_restrict_mem measurableSet_Ioc] with s hs hs'
    have hw := hdata s (sub hs')
    have hp := smooth_spatial dom hs κ (hf s) (Q := Q s) (G := G s) (L := L s)
      (hw.mono fun _ h => h.1) (hw.mono fun _ h => h.2.1) (hw.mono fun _ h => h.2.2) q
    unfold B R J
    rw [hp,inner_sub_right,inner_add_right,real_inner_smul_right,
      ContinuousLinearMap.adjoint_inner_right,real_inner_comm (G s) (D s q.val)]
    ring
  · filter_upwards [Lp.coeFn_sub (A t + J t) (κ • L t),Lp.coeFn_add (A t) (J t),
      Lp.coeFn_smul κ (L t),adjoint_value (D t) (G t) U hu] with x hx h₁ h₂ h₃
    unfold R
    rw [hx,Pi.sub_apply,h₁,Pi.add_apply,h₂,Pi.smul_apply,smul_eq_mul]
    exact congrArg (fun y => A t x + y - κ * L t x) h₃

end SingleControl.AppendixWall
