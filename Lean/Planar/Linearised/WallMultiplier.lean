module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.Linearised.WallBoundsKernel
public import Planar.Linearised.WallBoundsWeak
public import Planar.Linearised.Compatibility

/-! # Multiplication by a smooth coefficient up to the wall

Use spatial derivatives of the product on the compact time slab.
The estimates are taken on the domain itself, with no boundary
condition on either factor. The extension agrees almost everywhere
with the pointwise product, also on nonsmooth data.
-/

@[expose] public noncomputable section
namespace Planar.Linearised.Wall.Sobolev
open Set MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar.WallData (sample sample_ae restrictTo)
open FlowAnalysis.DifferentiatedPullback
open FlowAnalysis.UniformSobolevPullback (norm_iteratedFDeriv_slice_le)
open FlowAnalysis.StrongLinearEvolution (continuous_of_dense_locally_bounded continuous_uncurry)
open scoped ContDiff
variable {Ω Γ : Set Plane} (dom : Domain Ω Γ) {a : ℝ → Plane → ℝ}
local notation "μΩ" => volume.restrict Ω
set_option maxHeartbeats 800000

def multiply (ha : ContDiff ℝ ∞ (Function.uncurry a)) (t : ℝ) : Smooth →ₗ[ℝ] Smooth where
  toFun v := ⟨fun x => a t x * v.val x,
    (ha.comp ((contDiff_const (c := t)).prodMk contDiff_id)).mul (smooth v)⟩
  map_add' u v := Subtype.ext (funext fun x => mul_add (a t x) (u.val x) (v.val x))
  map_smul' r v := Subtype.ext (funext fun x => mul_left_comm (a t x) r (v.val x))

include dom in
theorem multiply_order (S : ℝ) (ha : ContDiff ℝ ∞ (Function.uncurry a)) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : Time S) (v : Smooth),
      (∫ x in Ω, ‖iteratedFDeriv ℝ j (multiply ha t v).val x‖ ^ 2) ≤
        C * jetEnergy μΩ j v.val := by
  let A := fun p : ℝ × Plane => a p.1 p.2 • ContinuousLinearMap.id ℝ ℝ
  have hA : ContDiff ℝ ∞ A := ha.smul contDiff_const
  obtain ⟨C,hC,hb⟩ := exists_pointwise_square_bound A Prod.snd hA contDiff_snd
    (Icc 0 S ×ˢ closure Ω) (isCompact_Icc.prod dom.bounded.isCompact_closure) j
  refine ⟨C,hC,?_⟩
  intro t v
  have hi := integrable_jetSquareSum μΩ j v.val (fun k _ => jet_integrable dom v k)
  rw [← integral_jetSquareSum _ _ _ (fun k _ => jet_integrable dom v k),← integral_const_mul]
  apply integral_mono_ae (jet_integrable dom (multiply ha t v) j) (hi.const_mul C)
  filter_upwards [ae_restrict_mem dom.isOpen.measurableSet] with x hx
  have hs := norm_iteratedFDeriv_slice_le
    (fun p : ℝ × Plane => A p (v.val p.2)) (hA.clm_apply ((smooth v).comp contDiff_snd))
    (t:ℝ) x j
  exact (pow_le_pow_left₀ (norm_nonneg _) hs 2).trans
    (hb _ (smooth v) ((t:ℝ),x) ⟨t.property,subset_closure hx⟩)

theorem multiply_uniform (S : ℝ) (ha : ContDiff ℝ ∞ (Function.uncurry a)) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : Time S) (v : Smooth),
      ‖jet dom m (multiply ha t v)‖ ≤ C * ‖jet dom m v‖ := by
  choose D hD hb using multiply_order dom S ha
  let C := ∑ j ∈ Finset.range (m + 1), D j
  have hC : 0 ≤ C := Finset.sum_nonneg (fun j _ => hD j)
  refine ⟨Real.sqrt C,Real.sqrt_nonneg _,?_⟩
  intro t v
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow,Real.sq_sqrt hC,jet_norm_sq,jet_norm_sq]
  unfold C
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum (fun j hj => ?_)
  exact (hb j t v).trans (mul_le_mul_of_nonneg_left
    (jetEnergy_mono μΩ v.val (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))) (hD j))

theorem multiply_exists (S : ℝ) (ha : ContDiff ℝ ∞ (Function.uncurry a)) (m : ℕ) :
    ∃ M : Perturbation S (State dom m), ∀ (t : Time S) (v : Smooth),
      M.op t (ofSmooth dom m v) = ofSmooth dom m (multiply ha t v) := by
  obtain ⟨C,hC,hb⟩ := multiply_uniform dom S ha m
  choose R hR he using fun t : Time S => extension dom m (multiply ha t) hC (hb t)
  have hc (v : Smooth) : Continuous (fun t : Time S => R t (ofSmooth dom m v)) := by
    simp only [he]
    have h := jet_continuous dom m (fun t => multiply ha t v)
      (ha.mul ((smooth v).comp contDiff_snd))
    exact (h.comp continuous_subtype_val).subtype_mk _
  have hs := continuous_of_dense_locally_bounded R (ofSmooth dom m) (dense dom m)
    hc (fun _ => ⟨C,Filter.Eventually.of_forall hR⟩)
  exact ⟨⟨R,continuous_uncurry R hs C hR,C,hC,hR⟩,he⟩

/-- Pointwise multiplication in the physical Sobolev space. -/
theorem multiplier_ae (S : ℝ) (ha : ContDiff ℝ ∞ (Function.uncurry a)) (m : ℕ) :
    ∃ M : Perturbation S (State dom m), ∀ (t : Time S) (v : State dom m),
      ⇑(scalar dom m (M.op t v)) =ᵐ[μΩ] fun x => a t x * scalar dom m v x := by
  obtain ⟨M,hM⟩ := multiply_exists dom S ha m
  refine ⟨M,?_⟩
  intro t v
  have hc : Continuous (a t) := ha.continuous.comp (continuous_const.prodMk continuous_id)
  let f := sample dom ⊤ (restrictTo dom hc)
  let L : Scalar Ω →L[ℝ] Scalar Ω := (ContinuousLinearMap.mul ℝ ℝ).holderL μΩ ⊤ 2 2 f
  have hl (w : Scalar Ω) : ⇑(L w) =ᵐ[μΩ] fun x => a t x * w x := by
    filter_upwards [(ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r := 2) f w,
      sample_ae dom ⊤ (restrictTo dom hc),ae_restrict_mem dom.isOpen.measurableSet]
      with x hx he ho
    exact hx.trans (by rw [show f x = a t x from he ho]; rfl)
  have he : scalar dom m (M.op t v) = L (scalar dom m v) := by
    refine congrFun ((dense dom m).equalizer
      ((scalar dom m).continuous.comp (M.op t).continuous)
      (L.continuous.comp (scalar dom m).continuous) ?_) v
    funext u
    simp only [Function.comp_apply,hM]
    apply Lp.ext
    filter_upwards [scalar_ae dom m (multiply ha t u),scalar_ae dom m u,
      hl (scalar dom m (ofSmooth dom m u))] with x hx hu hw
    rw [hx,hw,hu]
    rfl
  rw [he]
  exact hl _

end Planar.Linearised.Wall.Sobolev
