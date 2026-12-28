module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.RealSmoothSobolev
public import FlowAnalysis.UniformSobolevPullback
public import FlowAnalysis.SmoothSobolevFamily
public import FlowAnalysis.StrongLinearEvolution

@[expose] public section

/-!
# Actual bounded weighted pullback operators on closed real Sobolev spaces

The same-order bound already proved for actual smooth fields constructs a
continuous linear operator on their closed real Sobolev subspace. Its value
on every smooth field is the actual weighted composition. Uniform constants
on compact parameter sets are inherited without differentiating the input
field beyond the stated order.
-/

noncomputable section

namespace FlowAnalysis.SobolevPullbackOperator

open Set Periodization TorusSobolev CoreTransportSobolev RealSmoothSobolev
open SobolevWeightedPullback

/-- This linear map is defined by actual physical composition and multiplication. -/
def smoothOperator (d : Data) : SmoothField →ₗ[ℝ] SmoothField where
  toFun v := ⟨weighted d v, weighted_contDiff d v (smooth v),
    weighted_periodic d v (periodic v)⟩
  map_add' u v := by
    apply Subtype.ext
    funext x
    exact (d.coefficient x).map_add _ _
  map_smul' c v := by
    apply Subtype.ext
    funext x
    exact (d.coefficient x).map_smul c _

@[simp] theorem smoothOperator_apply (d : Data) (v : SmoothField) (x : ℝ × ℝ) :
    (smoothOperator d v : (ℝ × ℝ) → ℝ × ℝ) x =
      d.coefficient x ((v : (ℝ × ℝ) → ℝ × ℝ) (d.transport x)) := rfl

theorem smoothOperator_bounded (d : Data) (m : ℕ) :
    boundedOnSmooth m m (smoothOperator d) := by
  obtain ⟨C, hC, hb⟩ := exists_norm_bound d m
  exact ⟨C, hC, fun v => hb v (smooth v) (periodic v)⟩

/-- The extended map is a genuine bounded operator for the existing H^m norm. -/
def operator (d : Data) (m : ℕ) : Space m →L[ℝ] Space m :=
  extendOperator m m (smoothOperator d) (smoothOperator_bounded d m)

@[simp] theorem operator_ofSmooth (d : Data) (m : ℕ) (v : SmoothField) :
    operator d m (ofSmooth m v) = ofSmooth m (smoothOperator d v) :=
  extendOperator_ofSmooth m m _ _ v

theorem operator_norm_le (d : Data) (m : ℕ) (C : ℝ)
    (hC : ∀ v : SmoothField,
      ‖realize m (smoothOperator d v)‖ ≤ C * ‖realize m v‖) (v : Space m) :
    ‖operator d m v‖ ≤ C * ‖v‖ :=
  extendOperator_norm_le m m _ _ C hC v

theorem operator_opNorm_le (d : Data) (m : ℕ) (C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ v : SmoothField,
      ‖realize m (smoothOperator d v)‖ ≤ C * ‖realize m v‖) :
    ‖operator d m‖ ≤ C :=
  extendOperator_opNorm_le m m _ _ C hC hb

/-- Equality on actual physical smooth fields determines the entire extension. -/
theorem operator_eq_of_smooth (d e : Data) (m : ℕ)
    (heq : ∀ v : SmoothField, smoothOperator d v = smoothOperator e v) :
    operator d m = operator e m := by
  apply DFunLike.coe_injective
  exact (ofSmooth_dense m).equalizer (operator d m).continuous (operator e m).continuous
    (funext fun v => by simp only [Function.comp_apply, operator_ofSmooth, heq])

theorem operator_identity (d : Data) (m : ℕ)
    (hA : ∀ x, d.coefficient x = ContinuousLinearMap.id ℝ (ℝ × ℝ))
    (hΦ : ∀ x, d.transport x = x) :
    operator d m = ContinuousLinearMap.id ℝ (Space m) := by
  apply DFunLike.coe_injective
  apply (ofSmooth_dense m).equalizer (operator d m).continuous continuous_id
  funext v
  change operator d m (ofSmooth m v) = ofSmooth m v
  rw [operator_ofSmooth]
  congr 1
  apply Subtype.ext
  funext x
  simp only [smoothOperator_apply, hA, hΦ, ContinuousLinearMap.id_apply]

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- A uniform bound for the actual extended operators, chosen before both
the parameter and the possibly nonsmooth input. -/
theorem exists_uniform_opNorm_bound (d : P → Data)
    (hA : ContDiff ℝ (⊤ : ℕ∞) (fun q : P × (ℝ × ℝ) => (d q.1).coefficient q.2))
    (hΦ : ContDiff ℝ (⊤ : ℕ∞) (fun q : P × (ℝ × ℝ) => (d q.1).transport q.2))
    (S : Set P) (hS : IsCompact S) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ S, ‖operator (d p) m‖ ≤ C := by
  obtain ⟨C, hC, hb⟩ := UniformSobolevPullback.exists_uniform_norm_bound d hA hΦ S hS m
  exact ⟨C, hC, fun p hp => operator_opNorm_le (d p) m C hC
    (fun v => hb p hp v (smooth v) (periodic v))⟩

/-- Parameter continuity on the physical dense domain follows from actual
joint spatial smoothness and the proved Fourier Sobolev continuity bridge. -/
theorem continuous_apply_ofSmooth (d : P → Data)
    (hA : ContDiff ℝ (⊤ : ℕ∞) (fun q : P × (ℝ × ℝ) => (d q.1).coefficient q.2))
    (hΦ : ContDiff ℝ (⊤ : ℕ∞) (fun q : P × (ℝ × ℝ) => (d q.1).transport q.2))
    (m : ℕ) (v : SmoothField) :
    Continuous (fun p => operator (d p) m (ofSmooth m v)) := by
  simp only [operator_ofSmooth]
  apply Continuous.subtype_mk
  exact SmoothSobolevFamily.continuous_planarSobolev m
    (fun p => weighted (d p) v) (hA.clm_apply ((smooth v).comp hΦ))
    (fun p => weighted_periodic (d p) v (periodic v))

/-- Strong continuity on every vector is proved by approximation from the
actual smooth domain and the compact-uniform operator estimate. -/
theorem continuous_apply [ProperSpace P] (d : P → Data)
    (hA : ContDiff ℝ (⊤ : ℕ∞) (fun q : P × (ℝ × ℝ) => (d q.1).coefficient q.2))
    (hΦ : ContDiff ℝ (⊤ : ℕ∞) (fun q : P × (ℝ × ℝ) => (d q.1).transport q.2))
    (m : ℕ) (v : Space m) : Continuous (fun p => operator (d p) m v) := by
  apply StrongLinearEvolution.continuous_of_dense_locally_bounded
    (fun p => operator (d p) m) (ofSmooth m) (ofSmooth_dense m)
    (continuous_apply_ofSmooth d hA hΦ m)
  intro p
  obtain ⟨C, _, hb⟩ := exists_uniform_opNorm_bound d hA hΦ
    (Metric.closedBall p 1) (isCompact_closedBall p 1) m
  exact ⟨C, Filter.mem_of_superset (Metric.closedBall_mem_nhds p (by norm_num))
    (fun q hq => hb q hq)⟩

end FlowAnalysis.SobolevPullbackOperator
