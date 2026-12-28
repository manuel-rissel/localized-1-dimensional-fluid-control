module
public import Boundary.AtlasDensity
public import Boundary.Spatial
public import PDE.Spaces.Sobolev.Inequalities.Poincare.Mean.Compactness

/-!
# The first-order graph norm of a square

Once the weak gradient of the square is identified, Hölder's inequality
controls both its base coordinate and its gradient in L¹.
-/

@[expose] public section
noncomputable section
namespace LocalizedBoundary
open Set Spatial MeasureTheory SobolevSpace SobolevSpace.GraphSpace
open scoped Sobolev

private theorem product_norm_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure Vec} {v : Vec → ℝ} {G : Vec → E} (hv : MemLp v 2 μ) (hG : MemLp G 2 μ) :
    (eLpNorm (v • G) 1 μ).toReal ≤ (eLpNorm v 2 μ).toReal * (eLpNorm G 2 μ).toReal := by
  rw [← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top hv.eLpNorm_ne_top hG.eLpNorm_ne_top)
    (eLpNorm_smul_le_mul_eLpNorm hv.aestronglyMeasurable hG.aestronglyMeasurable)

/-- Realize the square in W¹,¹ with a bound in terms of the original L² norms. -/
theorem square_norm {Ω : Set Vec} (v : Vec → ℝ) (G : Vec → Vec)
    (hv : MemLp v 2 (volume.restrict Ω)) (hG : MemLp G 2 (volume.restrict Ω))
    (hd : ∀ i, HasWeakDerivativeOn Ω [i] (fun x => v x ^ 2) (fun x => 2 * v x * G x i)) :
    ∃ U : W^{1,1}(Ω), baseRepresentative U =ᵐ[volume.restrict Ω] (fun x => v x ^ 2) ∧
      ‖U‖ ≤ 4 * (eLpNorm v 2 (volume.restrict Ω)).toReal *
        ((eLpNorm v 2 (volume.restrict Ω)).toReal + (eLpNorm G 2 (volume.restrict Ω)).toReal) := by
  have he : (fun x => v x ^ 2) = v • v := funext fun x ↦ sq (v x)
  have hp : MemLp (fun x => v x ^ 2) 1 (volume.restrict Ω) := he.symm ▸ hv.smul hv
  have hq : MemLp ((2 : ℝ) • (v • G)) 1 (volume.restrict Ω) :=
    (hv.smul (r := 1) hG).const_smul _
  obtain ⟨U, hU, hD⟩ := exists_of_weakGradient hp hq (fun i ↦ by
    change HasWeakDerivativeOn Ω [i] (fun x => v x ^ 2)
      (fun x => ((2 : ℝ) • (v x • G x) : Vec) i)
    simpa only [PiLp.smul_apply, smul_eq_mul, mul_assoc] using hd i)
  refine ⟨U, hU, (norm_le_base_add_gradient U).trans ?_⟩
  rw [Lp.norm_def, Lp.norm_def]
  change (eLpNorm (baseRepresentative U) 1 (volume.restrict Ω)).toReal +
    (2 : ℕ) * (eLpNorm (⇑(∇ U)) 1 (volume.restrict Ω)).toReal ≤ _
  rw [eLpNorm_congr_ae hU, he, eLpNorm_congr_ae hD, eLpNorm_const_smul, ENNReal.toReal_mul,
    toReal_enorm]
  rw [show ‖(2 : ℝ)‖ = 2 by norm_num, Nat.cast_ofNat]
  change (eLpNorm (v • v) 1 (volume.restrict Ω)).toReal +
    2 * (2 * (eLpNorm (v • G) 1 (volume.restrict Ω)).toReal) ≤ _
  nlinarith [product_norm_one hv hv, product_norm_one hv hG,
    sq_nonneg (eLpNorm v 2 (volume.restrict Ω)).toReal]

end LocalizedBoundary
