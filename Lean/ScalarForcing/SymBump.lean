module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.KillingRigidity

/-! # Compact tests invariant under reflection in the horizontal axis -/

@[expose] public section
noncomputable section
namespace ControlFoundations.ScalarForcing

open FlowAnalysis MeasureTheory Set KillingRigidity

/-- Reflection in the first coordinate axis. -/
def flipY : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-(ContinuousLinearMap.snd ℝ ℝ ℝ))

@[simp] theorem flipY_apply (p : ℝ × ℝ) : flipY p = (p.1,-p.2) := rfl

theorem integral_flipY (f : (ℝ × ℝ) → ℝ) : (∫ p, f (flipY p)) = ∫ p, f p := by
  let S := MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) (MeasurableEquiv.neg ℝ)
  have h : MeasurePreserving S volume volume :=
    (MeasurePreserving.id (volume : Measure ℝ)).prod (Measure.measurePreserving_neg volume)
  exact h.integral_comp' f


/-- A smooth radial unit-mass bump. The squared Euclidean radius is used
inside the cutoff, and support is controlled in the product norm. -/
theorem radial_bump {O : Set (ℝ × ℝ)} (a : ℝ) {r : ℝ} (hr : 0 < r)
    (h : Metric.ball (a,(0:ℝ)) r ⊆ O) :
    ∃ φ : localTests O, tsupport (φ : SchwartzMap (ℝ × ℝ) ℝ) ⊆ Metric.ball (a,(0:ℝ)) r ∧
      (∀ p, 0 ≤ (φ : SchwartzMap (ℝ × ℝ) ℝ) p) ∧
      (∫ p, (φ : SchwartzMap (ℝ × ℝ) ℝ) p) = 1 ∧
      ∀ p q : ℝ × ℝ, (p.1 - a)^2 + p.2^2 = (q.1 - a)^2 + q.2^2 →
        (φ : SchwartzMap (ℝ × ℝ) ℝ) p = (φ : SchwartzMap (ℝ × ℝ) ℝ) q := by
  let f := fun p : ℝ × ℝ => expNegInvGlue ((r/2)^2 - ((p.1 - a)^2 + p.2^2))
  have hs : ContDiff ℝ (⊤ : ℕ∞) f :=
    expNegInvGlue.contDiff.comp (by fun_prop)
  have ht : tsupport f ⊆ Metric.closedBall (a,(0:ℝ)) (r/2) := by
    apply closure_minimal _ Metric.isClosed_closedBall
    intro x hx
    have hpos : 0 < (r/2)^2 - ((x.1 - a)^2 + x.2^2) :=
      lt_of_not_ge (fun hn => hx (expNegInvGlue.zero_of_nonpos hn))
    rw [Metric.mem_closedBall,dist_eq_norm,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,
      sub_zero,Real.norm_eq_abs,Real.norm_eq_abs,max_le_iff,abs_le,abs_le]
    constructor <;> constructor <;> nlinarith [sq_nonneg (x.1-a),sq_nonneg x.2]
  have hc : HasCompactSupport f :=
    (isCompact_closedBall (a,(0:ℝ)) (r/2)).of_isClosed_subset (isClosed_tsupport f) ht
  have hi : Integrable f := hs.continuous.integrable_of_hasCompactSupport hc
  have hm : 0 < ∫ p, f p := by
    apply (integral_pos_iff_support_of_nonneg (fun p => expNegInvGlue.nonneg _) hi).mpr
    apply hs.continuous.isOpen_support.measure_pos volume
    refine ⟨(a,0),?_⟩
    exact (expNegInvGlue.pos_of_pos (show 0 < (r/2)^2 - ((a-a)^2 + (0:ℝ)^2) by
      simp; positivity)).ne'
  let F := fun p => f p * (∫ q, f q)⁻¹
  have hF : ContDiff ℝ (⊤ : ℕ∞) F := hs.mul contDiff_const
  have htF : tsupport F ⊆ Metric.ball (a,(0:ℝ)) r :=
    tsupport_mul_subset_left.trans (ht.trans (Metric.closedBall_subset_ball (by linarith)))
  refine ⟨testOfSmoothCompact hF hc.mul_right (htF.trans h),htF,?_,?_,?_⟩
  · intro p
    exact mul_nonneg (expNegInvGlue.nonneg _) (inv_nonneg.mpr hm.le)
  · change (∫ p, f p * (∫ q, f q)⁻¹) = 1
    rw [integral_mul_const,mul_inv_cancel₀ hm.ne']
  · intro p q hpq
    change F p = F q
    simp only [F,f,hpq]

/-- A radial test gives the coordinate reflection required by the torque. -/
theorem symmetric_bump {O : Set (ℝ × ℝ)} (a : ℝ) {r : ℝ} (hr : 0 < r)
    (h : Metric.ball (a,(0:ℝ)) r ⊆ O) :
    ∃ φ : localTests O, tsupport (φ : SchwartzMap (ℝ × ℝ) ℝ) ⊆ Metric.ball (a,(0:ℝ)) r ∧
      (∀ p, 0 ≤ (φ : SchwartzMap (ℝ × ℝ) ℝ) p) ∧
      (0 < ∫ p, (φ : SchwartzMap (ℝ × ℝ) ℝ) p) ∧
      (∀ p : ℝ × ℝ, (φ : SchwartzMap (ℝ × ℝ) ℝ) (p.1,-p.2) = (φ : SchwartzMap (ℝ × ℝ) ℝ) p) := by
  obtain ⟨φ,hs,hn,hm,hR⟩ := radial_bump a hr h
  exact ⟨φ,hs,hn,hm.symm ▸ zero_lt_one,fun p => hR _ _ (by simp)⟩

end ControlFoundations.ScalarForcing
