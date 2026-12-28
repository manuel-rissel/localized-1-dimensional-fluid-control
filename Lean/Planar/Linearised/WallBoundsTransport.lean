module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.Linearised.WallBounds

/-! # Uniform bounds for transport of smooth vorticity in all orders -/

@[expose] public noncomputable section
namespace Planar.Linearised.Wall.Operators
open Set MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open FlowAnalysis.DifferentiatedPullback
open FlowAnalysis.UniformSobolevPullback (norm_iteratedFDeriv_slice_le)
open Planar.Linearised.Wall.Sobolev
open scoped ContDiff
variable {Ω Γ : Set Plane} {dom : Domain Ω Γ} {V : ℝ → Plane → Plane} {S : ℝ}
variable (A : Operators dom V S)

local notation "I" => Time S
local notation "μΩ" => volume.restrict Ω
set_option maxHeartbeats 420000

/-- Pull back by the motion from t to s. The resulting field is supplied
on the plane and evaluated on the physical fluid below. -/
def pull (t s : ℝ) : Smooth →ₗ[ℝ] Smooth where
  toFun v := ⟨v.val ∘ A.motion s t, (Sobolev.smooth v).comp
    (A.smooth.comp ((contDiff_const (c := (s,t))).prodMk contDiff_id))⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem pull_formula (t s : I) (v : Smooth) :
    (A.pull t s v).val = v.val ∘ A.flow.Φ s t := by
  rw [A.agrees]
  rfl

theorem pull_continuous (m : ℕ) (v : Smooth) :
    Continuous (fun p : I × I => jet dom m (A.pull p.1 p.2 v)) :=
  (jet_continuous dom m (fun p : ℝ × ℝ => A.pull p.2 p.1 v) ((Sobolev.smooth v).comp A.smooth)).comp
    ((continuous_subtype_val.comp continuous_snd).prodMk (continuous_subtype_val.comp continuous_fst))

theorem order_bound (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t s : I) (v : Smooth),
      (∫ x in Ω, ‖iteratedFDeriv ℝ j (A.pull t s v).val x‖ ^ 2) ≤
        C * jetEnergy μΩ j v.val := by
  let K := Icc 0 S ×ˢ Icc 0 S
  have hk : IsCompact K := isCompact_Icc.prod isCompact_Icc
  let Φ := fun p : (ℝ × ℝ) × Plane => A.motion p.1.1 p.1.2 p.2
  obtain ⟨C,hC,hb⟩ := exists_pointwise_square_bound (fun _ => ContinuousLinearMap.id ℝ ℝ)
    Φ contDiff_const A.smooth _ (hk.prod dom.bounded.isCompact_closure) j
  refine ⟨C,hC,?_⟩
  intro t s v
  have hmp : MeasurePreserving (A.motion s t) μΩ μΩ := by
    rw [← A.agrees]
    exact A.flow.area s t
  have hi := integrable_jetSquareSum μΩ j v.val (fun k _ => jet_integrable dom v k)
  have hi' : Integrable (fun x => jetSquareSum j v.val (A.motion s t x)) μΩ :=
    hmp.integrable_comp_of_integrable hi
  have he : (∫ x in Ω, jetSquareSum j v.val (A.motion s t x)) = jetEnergy μΩ j v.val := by
    rw [← integral_map hmp.measurable.aemeasurable]
    · rw [hmp.map_eq,integral_jetSquareSum _ _ _ (fun k _ => jet_integrable dom v k)]
    · simpa only [hmp.map_eq] using hi.aestronglyMeasurable
  rw [← he,← integral_const_mul]
  apply integral_mono_ae (jet_integrable dom (A.pull t s v) j) (hi'.const_mul C)
  filter_upwards [ae_restrict_mem dom.isOpen.measurableSet] with x hx
  have hs := norm_iteratedFDeriv_slice_le (v.val ∘ Φ) ((Sobolev.smooth v).comp A.smooth)
    ((s:ℝ),(t:ℝ)) x j
  exact (pow_le_pow_left₀ (norm_nonneg _) hs 2).trans
    (hb _ (Sobolev.smooth v) (((s:ℝ),(t:ℝ)),x) ⟨⟨s.property,t.property⟩,subset_closure hx⟩)

/-- One constant controls every pair of times and all smooth input data,
with no loss of derivatives. -/
theorem pull_bound (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t s : I) (v : Smooth),
      ‖jet dom m (A.pull t s v)‖ ≤ C * ‖jet dom m v‖ := by
  choose D hD hb using A.order_bound
  let C := ∑ j ∈ Finset.range (m + 1), D j
  have hC : 0 ≤ C := Finset.sum_nonneg (fun j _ => hD j)
  refine ⟨Real.sqrt C,Real.sqrt_nonneg _,?_⟩
  intro t s v
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow,Real.sq_sqrt hC,jet_norm_sq,jet_norm_sq]
  unfold C
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum (fun j hj => ?_)
  exact (hb j t s v).trans (mul_le_mul_of_nonneg_left
    (jetEnergy_mono μΩ v.val (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))) (hD j))

end Planar.Linearised.Wall.Operators
