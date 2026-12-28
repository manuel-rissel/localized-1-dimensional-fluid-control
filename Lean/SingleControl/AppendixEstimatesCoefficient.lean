module
public import SingleControl.AppendixEstimatesCurve

/-! Simultaneous convergence for arbitrary countable lists of pivot coefficients. -/

@[expose] public noncomputable section
namespace SingleControl.AppendixEstimates
open Set MeasureTheory Filter Metric
open PDE.Analysis.Evolution
open scoped Topology Interval InnerProductSpace ENNReal
variable {a b δ B C M V ε η : ℝ}
variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  (T : GelfandTriple (V := X) (H := Y))
local notation "μ" => volume.restrict (Icc a b)
local notation "D" => StrongDual ℝ X
open scoped BoundedContinuousFunction

def WeakDerivative (u : Lp X 2 μ) (q : Lp D 2 μ) : Prop :=
  HasWeakTimeDerivativeOn (Ioo a b) (fun t => T.energyToDual (u t)) q

theorem initial (hab : a < b) {u : Lp X 2 μ} {q : Lp D 2 μ} (h : WeakDerivative T u q) :
    ∃ c : D, ∀ᵐ t ∂μ, curve q c t = T.energyToDual (u t) := by
  obtain ⟨c,hc⟩ := weak_primitive hab ((Lp.memLp q).integrable (by norm_num)) h
  exact ⟨c,hc.mono fun _ ht => ht.symm⟩

theorem dual_bound (hab : a < b) {u : Lp X 2 μ} {q : Lp D 2 μ} {c : D}
    (hu : ‖u‖ ≤ B) (hq : ‖q‖ ≤ M) (he : ∀ᵐ t ∂μ, curve q c t = T.energyToDual (u t))
    {t : ℝ} (ht : t ∈ Icc a b) :
    ‖curve q c t‖ ≤ √(b-a)*M + ‖T.energyToDual‖ * √((b-a)⁻¹*B^2) := by
  obtain ⟨s,hs,hs',h⟩ := sampling hu (Set.Subset.refl _) hab he
  refine (norm_le_norm_sub_add (curve q c t) (curve q c s)).trans (add_le_add ?_ ?_)
  · have h₁ : |t-s| ≤ b-a := abs_sub_le_iff.mpr
      ⟨sub_le_sub ht.2 hs.1,sub_le_sub hs.2 ht.1⟩
    exact (half q c hs ht).trans (mul_le_mul (Real.sqrt_le_sqrt h₁) hq (norm_nonneg _)
      (Real.sqrt_nonneg _))
  · rw [hs']
    exact (T.energyToDual.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left h (norm_nonneg _))

def coefficient (hab : a ≤ b) (q : Lp D 2 μ) (c : D) (v : X) : Icc a b →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfCompact
    ⟨_,((curve_cont q c hab).clm_apply (continuousOn_const (c := v))).domRestrict⟩

theorem coefficient_compact (hab : a < b)
    (u : ℕ → Lp X 2 μ) (q : ℕ → Lp D 2 μ) (c : ℕ → D)
    (hu : ∀ i, ‖u i‖ ≤ B) (hq : ∀ i, ‖q i‖ ≤ M)
    (he : ∀ i, ∀ᵐ t ∂μ, curve (q i) (c i) t = T.energyToDual (u i t)) (v : X) :
    IsCompact (closure (range (fun i => coefficient hab.le (q i) (c i) v))) := by
  apply LocalizedBoundary.GalerkinTime.isCompact_closure_boundedContinuousFunction_of_sqrt_modulus
    (M := (√(b-a)*M + ‖T.energyToDual‖ * √((b-a)⁻¹*B^2)) * ‖v‖) (C := M*‖v‖)
  · rintro _ ⟨i,rfl⟩ t
    exact ((curve (q i) (c i) t).le_opNorm v).trans (mul_le_mul_of_nonneg_right
      (dual_bound T hab (hu i) (hq i) (he i) t.property) (norm_nonneg _))
  · rintro _ ⟨i,rfl⟩ s t
    rw [mul_comm (M*‖v‖),← mul_assoc]
    exact ((curve (q i) (c i) t - curve (q i) (c i) s).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right ((half _ _ s.property t.property).trans
        (mul_le_mul_of_nonneg_left (hq i) (Real.sqrt_nonneg _))) (norm_nonneg _))

end SingleControl.AppendixEstimates
