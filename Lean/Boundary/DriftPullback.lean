module
public import Boundary.ScalarSegment
public import Boundary.Balance

/-!
# The drift in fast time

The affine time change preserves null sets under pullback. It therefore
transfers the multiplier identity even when the exceptional spatial set
depends on the scalar being multiplied. The divergence identity follows
from the prescribed normal trace, since the tests vanish on the boundary.
-/

@[expose] public noncomputable section

variable [spatialPair : LocalizedBoundary.GatePair]

namespace LocalizedBoundary
open Set Spatial MeasureTheory
open scoped ContDiff InnerProductSpace

variable {b S δ : ℝ}

omit spatialPair in
theorem fastTime_quasiMeasurePreserving (b S : ℝ) (hδ : 0 < δ) :
    Measure.QuasiMeasurePreserving (fastTime b S δ)
      (volume.restrict (Icc 0 S)) (volume.restrict (Icc (b-δ*S) b)) := by
  have h : Measure.QuasiMeasurePreserving (fastTime b S δ) volume volume :=
    (quasiMeasurePreserving_add_left volume (b-δ*S)).comp
      (Measure.quasiMeasurePreserving_smul volume hδ.ne')
  apply h.restrict
  intro t ht
  refine ⟨le_add_of_nonneg_right (mul_nonneg hδ.le ht.1),?_⟩
  unfold fastTime
  linarith only [mul_le_mul_of_nonneg_left ht.2 hδ.le]

omit spatialPair in
/-- Pull back a square-integrable function on the physical interval.
The target may in particular be a space of bounded linear maps. -/
theorem fastTime_memLp_interval {V : Type*} [NormedAddCommGroup V] {f : ℝ → V}
    (hδ : 0 < δ) (hS : 0 ≤ S) (hf : MemLp f 2 (volume.restrict (Icc (b-δ*S) b))) :
    MemLp (fun t => f (fastTime b S δ t)) 2 (volume.restrict (Icc 0 S)) := by
  have hm := hf.aestronglyMeasurable.comp_quasiMeasurePreserving
    (fastTime_quasiMeasurePreserving b S hδ)
  have hi : IntervalIntegrable (fun t => ‖f t‖^2) volume (b-δ*S) b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le
      (sub_le_self b (mul_nonneg hδ.le hS))).mpr (hf.integrable_norm_pow (by norm_num))
  exact (memLp_two_iff_integrable_sq_norm hm).mpr
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hS).mp (fastTime_integrable hδ hi))

theorem drift_pullback {Ω Γ : Set Plane} {c : Chart Ω Γ} {w : HarmonicLifts c}
    {l : TraceLifts w} {ν : ℝ} {F : ℝ → H Ω} {x : X Ω} {α β : ℝ → ℝ}
    (s : ScalarSegment l ν (b-δ*S) b F x α β) (hδ : 0 < δ) (hS : 0 < S)
    (M : ℝ → Scalar Ω →L[ℝ] H Ω)
    (hm : MemLp M 2 (volume.restrict (Icc (b-δ*S) b)))
    (he : ∀ᵐ t ∂volume.restrict (Icc (b-δ*S) b), ∀ v : Scalar Ω,
      ∀ᵐ y ∂volume.restrict Ω, M t v y = v y • (l.motion α β s.z t).val 0 y) :
    ∃ D : ℝ → Scalar Ω →L[ℝ] H Ω, MemLp D 2 (volume.restrict (Icc 0 S)) ∧
      ∀ᵐ t ∂volume.restrict (Icc (0:ℝ) S), DriftMultiplier (D t) ∧
        ∀ v : Scalar Ω, ∀ᵐ y ∂volume.restrict Ω,
          D t v y = v y • ((δ • (l.motion α β s.z (fastTime b S δ t)).val 0 : H Ω) y) := by
  refine ⟨fun t => δ • M (fastTime b S δ t),
    (fastTime_memLp_interval hδ hS.le hm).const_smul δ,?_⟩
  filter_upwards [(fastTime_quasiMeasurePreserving b S hδ).ae he] with t ht
  let r := fastTime b S δ t
  let U := (l.motion α β s.z r).val 0
  have hmul (v : Scalar Ω) : ∀ᵐ y ∂volume.restrict Ω,
      (δ • M r v : H Ω) y = v y • ((δ • U : H Ω) y) := by
    filter_upwards [Lp.coeFn_smul δ (M r v),Lp.coeFn_smul δ U,ht v] with y hy hy' hv
    rw [hy,hy',Pi.smul_apply,Pi.smul_apply,hv]
    exact smul_comm _ _ _
  refine ⟨⟨δ • U,hmul,?_⟩,hmul⟩
  intro q hq k hs
  have hn : NormalTrace c (α r) (β r) U :=
    l.velocity.recover_normal w.mean.dom.curl_bijective (α r) (β r)
      (s.z r + β r • l.scalar.value)
  rw [real_inner_smul_right,gradTest,inner_ofTest,hn.divergence_free q hq k hs,mul_zero]

end LocalizedBoundary
