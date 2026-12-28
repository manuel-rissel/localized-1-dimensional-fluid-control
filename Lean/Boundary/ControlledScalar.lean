module
public import Boundary.VorticityTests
public import Boundary.CurlStress
public import Boundary.WallDifference
public import Boundary.DrivenComparison

/-!
# The equation satisfied by the part due to the wall

Derive the scalar equation in physical time before changing variables.
In fast time the homogeneous Dirichlet solution has exactly the same
force flux. Subtracting gives the equation with only the wall input.
-/
@[expose] public noncomputable section

variable [spatialPair : LocalizedBoundary.GatePair]

namespace LocalizedBoundary
open Set Spatial Filter MeasureTheory
open scoped ContDiff InnerProductSpace

variable {Ω Γ : Set Plane} {c : Chart Ω Γ} {w : HarmonicLifts c}
  {l : TraceLifts w} {ν b S δ : ℝ} {F : ℝ → H Ω} {x : X Ω} {α β : ℝ → ℝ}
  {D : ℝ → Scalar Ω →L[ℝ] H Ω} {z : ℝ → Scalar Ω} {G : ℝ → H Ω}

private theorem lift_jet (a : ℝ) (r : Scalar Ω) (V : H Ω) (hr : DirichletGraph r V)
    (j : VorticityLift c) :
    LiftGraph (r + a • j.value) (V + a • gradTest Ω j.ζ j.smooth j.compact)
      (fun x => a * j.ζ x) := by
  refine ⟨contDiff_const.mul j.smooth,r,V,hr,?_,?_⟩
  · filter_upwards [Lp.coeFn_add r (a • j.value),Lp.coeFn_smul a j.value,j.value_ae]
      with y h₁ h₂ h₃
    rw [h₁,Pi.add_apply,h₂,Pi.smul_apply,h₃,smul_eq_mul]
  let P := gradTest Ω j.ζ j.smooth j.compact
  filter_upwards [Lp.coeFn_add V (a • P),Lp.coeFn_smul a P,
    gradTest_ae Ω _ j.smooth j.compact] with y h₁ h₂ h₃
  have hgrad : gradient (fun y => a * j.ζ y) y = a • gradient j.ζ y := by
    change gradMap (fderiv ℝ (fun y => a * j.ζ y) y) = a • gradMap (fderiv ℝ j.ζ y)
    rw [fderiv_const_mul (j.smooth.differentiable (by simp) y) a,map_smul]
  change (V + a • P : H Ω) y = _
  change P y = _ at h₃
  rw [h₁,Pi.add_apply,h₂,Pi.smul_apply,h₃,hgrad]

set_option maxHeartbeats 1000000 in
theorem ScalarSegment.remove_bulk (s : ScalarSegment l ν (b-δ*S) b F x α β)
    (hg : s.graphBound) (ha : Continuous α) (hb : Continuous β)
    (hS : 0 < S) (hδ : 0 < δ) (hf : MemLp F 2 (volume.restrict (Icc 0 b)))
    (hd : ∀ᵐ t ∂volume.restrict (Icc (0:ℝ) S), ∀ f : Scalar Ω, ∀ᵐ y ∂volume.restrict Ω,
      D t f y = f y • ((δ • (l.motion α β s.z (fastTime b S δ t)).val 0 : H Ω) y))
    (hz : WeakDirichlet ν b S δ F D z G) (hstart : 0 ≤ b - δ*S) :
    ∃ W, WallPath (δ*ν) S D
      ((fun t => s.z (fastTime b S δ t) + β (fastTime b S δ t) • l.scalar.value) - z) W
      (fun t y => β (fastTime b S δ t) * l.scalar.ζ y) := by
  let I := Icc (b-δ*S) b
  let Z (t : ℝ) := s.z t + β t • l.scalar.value
  obtain ⟨V,hV,hg⟩ := hg
  let U (t : ℝ) := (l.motion α β s.z t).val 0
  let P := gradTest Ω l.scalar.ζ l.scalar.smooth l.scalar.compact
  let A (t : ℝ) := V t + β t • P
  have hc : ContinuousOn Z I := s.continuous.add (hb.smul continuous_const).continuousOn
  have hA : MemLp A 2 (volume.restrict I) := by
    apply hV.add
    have hp : Continuous (fun t => β t • P) := hb.smul continuous_const
    exact (memLp_two_iff_integrable_sq_norm hp.aestronglyMeasurable).mpr
      ((hp.norm.pow 2).continuousOn.integrableOn_compact isCompact_Icc)
  have hj : ∀ᵐ t ∂volume.restrict I, LiftGraph (Z t) (A t) (fun y => β t * l.scalar.ζ y) :=
    hg.mono (fun _ h => lift_jet _ _ _ h _)
  obtain ⟨M,hM,hE⟩ := l.motion_multiplier ha hb hV hg
  have htr : MemLp (fun t => M t (Z t)) 2 (volume.restrict I) := by
    obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
    have hcont : Continuous (fun p : (Scalar Ω →L[ℝ] H Ω) × Scalar Ω => p.1 p.2) :=
      continuous_fst.clm_apply continuous_snd
    refine hM.of_le_mul (c := B) (hcont.comp_aestronglyMeasurable
      (hM.aestronglyMeasurable.prodMk (hc.aestronglyMeasurable measurableSet_Icc))) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact ((M t).le_opNorm _).trans
      ((mul_le_mul_of_nonneg_left (hB t ht) (norm_nonneg _)).trans_eq (mul_comm _ _))
  have hF := hf.mono_measure (Measure.restrict_mono_set _ (Icc_subset_Icc_left hstart))
  have hcurl (t : ℝ) : IsCurl (l.motion α β s.z t) (Z t) :=
    l.velocity.recover_curl w.mean.dom.curl_bijective _ _ _
  have he : IntervalFlux (b-δ*S) b Z
      (fun t => M t (Z t) - ν • A t + turnField Ω (F t)) := by
    refine s.curl_increment (sub_lt_self b (mul_pos hδ hS)) hc hcurl hj ?_
      ((htr.sub (hA.const_smul ν)).add ((turnField Ω).comp_memLp' hF))
    filter_upwards [hE] with t ht
    exact curl_stress w.mean.dom _ (l.velocity.recover_normal w.mean.dom.curl_bijective _ _ _)
      (hcurl t) _ (ht (Z t))
  let T := fastTime b S δ
  have hT : MapsTo T (Icc 0 S) I := by
    intro t ht
    refine ⟨le_add_of_nonneg_right (mul_nonneg hδ.le ht.1),?_⟩
    unfold T fastTime
    linarith only [mul_le_mul_of_nonneg_left ht.2 hδ.le]
  have hμ := fastTime_quasiMeasurePreserving b S hδ
  refine ⟨(fun t => A (T t)) - G,weak_difference hz (fastTime_memLp hδ hS.le hstart le_rfl hf)
    (hc.comp (continuous_const.add (continuous_const.mul continuous_id)).continuousOn hT)
    (fastTime_memLp_interval hδ hS.le hA) (hμ.ae hj) ((he.fast hδ).congr_flux ?_)⟩
  filter_upwards [hd,hμ.ae hE] with t ht ht'
  have hmul : δ • M (T t) (Z (T t)) = D t (Z (T t)) := by
    apply Lp.ext
    filter_upwards [ht (Z (T t)),ht' (Z (T t)),Lp.coeFn_smul δ (U (T t)),
      Lp.coeFn_smul δ (M (T t) (Z (T t)))] with y h₁ h₂ h₃ h₄
    change D t (Z (T t)) y = Z (T t) y • ((δ • U (T t) : H Ω) y) at h₁
    change M (T t) (Z (T t)) y = _ at h₂
    rw [h₄,Pi.smul_apply,h₂,h₁,h₃,Pi.smul_apply]
    exact smul_comm _ _ _
  rw [smul_add,smul_sub,smul_smul]
  exact congrArg (fun v => v - (δ*ν) • A (T t) + δ • turnField Ω (F (T t))) hmul

end LocalizedBoundary
