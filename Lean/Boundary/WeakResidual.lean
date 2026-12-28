module

public import Boundary.Equation

/-!
# Integrability of the momentum residual up to the endpoints

For compactly supported spatial tests the quadratic term is a pairing
of two continuous L² curves. The second is obtained by multiplying a
component of the velocity by a bounded vector field. Viscosity and force
only need the L² energy assumptions.
-/

@[expose] public section
noncomputable section
namespace LocalizedBoundary.Free

open Set MeasureTheory Spatial
open scoped InnerProductSpace

variable {Ω : Set Plane} {a b ν : ℝ} {φ : Plane → Vec}

theorem velocity_pairing (hφ : MemLp φ 2 (volume.restrict Ω)) (U : H Ω) :
    IntegrableOn (fun x => ⟪U x, φ x⟫_ℝ) Ω ∧
    (∫ x in Ω, ⟪U x, φ x⟫_ℝ) = ⟪U, hφ.toLp φ⟫_ℝ := by
  have he : (fun x => ⟪U x, φ x⟫_ℝ) =ᵐ[volume.restrict Ω]
      (fun x => ⟪U x, (hφ.toLp φ) x⟫_ℝ) := by
    filter_upwards [hφ.coeFn_toLp] with x hx
    rw [hx]
  rw [L2.inner_def]
  exact ⟨(L2.integrable_inner (𝕜 := ℝ) U (hφ.toLp φ)).congr he.symm, integral_congr_ae he⟩

theorem multiplier (Ω : Set Plane) (i : Fin 2) (hφ : Continuous φ) (hk : HasCompactSupport φ) :
    ∃ M : H Ω → H Ω, Continuous M ∧ ∀ U : H Ω,
      ⇑(M U) =ᵐ[volume.restrict Ω] fun x => U x i • φ x := by
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuous hφ
  have hb (v : Vec) (x : Plane) : ‖v i • φ x‖ ≤ C * ‖v‖ := by
    rw [norm_smul,mul_comm]
    exact mul_le_mul (hC x) (PiLp.norm_apply_le v i) (norm_nonneg _)
      ((norm_nonneg _).trans (hC x))
  have hm (U : H Ω) : MemLp (fun x => U x i • φ x) 2 (volume.restrict Ω) := by
    have h : AEStronglyMeasurable (fun x => U x i) (volume.restrict Ω) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable U)
    exact (Lp.memLp U).of_le_mul (h.smul hφ.aestronglyMeasurable)
      (Filter.Eventually.of_forall (fun x => hb (U x) x))
  let M : H Ω → H Ω := fun U => (hm U).toLp _
  refine ⟨M, ?_, fun U => (hm U).coeFn_toLp⟩
  have hpos : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hl : LipschitzWith ⟨C,hpos⟩ M := by
    apply lipschitzWith_iff_norm_sub_le.mpr
    intro U V
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [Lp.coeFn_sub (M U) (M V),Lp.coeFn_sub U V,(hm U).coeFn_toLp,(hm V).coeFn_toLp]
      with x hx hy hu hv
    simp only [M] at hx ⊢
    rw [hx,hy,Pi.sub_apply,Pi.sub_apply,hu,hv,← sub_smul]
    exact hb (U x - V x) x
  exact hl.continuous

def Pairable (Ω : Set Plane) (a b : ℝ) (f : ℝ → Plane → ℝ) : Prop :=
  (∀ t, IntegrableOn (f t) Ω) ∧ IntegrableOn (fun t => ∫ x in Ω, f t x) (Icc a b)

namespace Pairable

variable {f g : ℝ → Plane → ℝ} {U : ℝ → H Ω}

theorem add (hf : Pairable Ω a b f) (hg : Pairable Ω a b g) :
    Pairable Ω a b (fun t x => f t x + g t x) := by
  refine ⟨fun t => (hf.1 t).add (hg.1 t), ?_⟩
  simp only [integral_add (hf.1 _) (hg.1 _)]
  exact hf.2.add hg.2

theorem sub (hf : Pairable Ω a b f) (hg : Pairable Ω a b g) :
    Pairable Ω a b (fun t x => f t x - g t x) := by
  refine ⟨fun t => (hf.1 t).sub (hg.1 t), ?_⟩
  simp only [integral_sub (hf.1 _) (hg.1 _)]
  exact hf.2.sub hg.2

theorem mul {χ : ℝ → ℝ} (hf : Pairable Ω a b f) (hχ : Continuous χ) :
    Pairable Ω a b (fun t x => χ t * f t x) := by
  refine ⟨fun t => (hf.1 t).const_mul _, ?_⟩
  simp only [integral_const_mul]
  exact IntegrableOn.continuousOn_mul hχ.continuousOn hf.2 isCompact_Icc

theorem linear (hU : IntegrableOn U (Icc a b)) (hφ : MemLp φ 2 (volume.restrict Ω)) :
    Pairable Ω a b (fun t x => ⟪U t x, φ x⟫_ℝ) := by
  refine ⟨fun t => (velocity_pairing hφ _).1,?_⟩
  simp only [(velocity_pairing hφ _).2]
  exact hU.inner_const _

theorem quadratic (hU : ContinuousOn U (Icc a b))
    (hφ : Continuous φ) (hk : HasCompactSupport φ) (i : Fin 2) :
    Pairable Ω a b (fun t x => U t x i * ⟪U t x, φ x⟫_ℝ) := by
  obtain ⟨M,hM,h⟩ := multiplier Ω i hφ hk
  have he (t : ℝ) : (fun x => U t x i * ⟪U t x, φ x⟫_ℝ) =ᵐ[volume.restrict Ω]
      (fun x => ⟪U t x,M (U t) x⟫_ℝ) := by
    filter_upwards [h (U t)] with x hx
    rw [hx,real_inner_smul_right]
  refine ⟨fun t => (L2.integrable_inner (𝕜 := ℝ) (U t) (M (U t))).congr (he t).symm,?_⟩
  have hh (t : ℝ) : (∫ x in Ω, U t x i * ⟪U t x, φ x⟫_ℝ) = ⟪U t, M (U t)⟫_ℝ :=
    (integral_congr_ae (he t)).trans (L2.inner_def _ _).symm
  simp only [hh]
  exact (hU.inner (hM.comp_continuousOn hU)).integrableOn_Icc

end Pairable

theorem residual_pairable {U F : ℝ → H Ω} {u : ℝ → H1 Ω} {χ : ℝ → ℝ}
    (hU : ContinuousOn U (Icc a b)) (hu : MemLp u 2 (volume.restrict (Ioo a b)))
    (hF : MemLp F 2 (volume.restrict (Icc a b)))
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hk : HasCompactSupport φ)
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) :
    Pairable Ω a b (fun t => residual ν (U t) (u t) (F t) φ χ t) := by
  have hf : MemLp φ 2 (volume.restrict Ω) := hφ.continuous.memLp_of_hasCompactSupport hk
  rw [Measure.restrict_congr_set Ioo_ae_eq_Icc] at hu
  have hdir (i : Fin 2) :
      Pairable Ω a b (fun t x => ν * ⟪(u t).val i.succ x, fderiv ℝ φ x (axis i)⟫_ℝ -
        U t x i * ⟪U t x, fderiv ℝ φ x (axis i)⟫_ℝ) := by
    have hval : IntegrableOn (fun t => (u t).val i.succ) (Icc a b) :=
      ((coord Ω i.succ).comp (H1 Ω).subtypeL).integrable_comp (hu.integrable (by norm_num))
    have hcont := (hφ.continuous_fderiv (by simp)).clm_apply (continuous_const (y := axis i))
    have hcomp := hk.fderiv_apply ℝ (axis i)
    exact ((Pairable.linear hval (hcont.memLp_of_hasCompactSupport hcomp)).mul
      (continuous_const (y := ν))).sub (Pairable.quadratic hU hcont hcomp i)
  change Pairable Ω a b (fun t x => residual ν (U t) (u t) (F t) φ χ t x)
  simp only [Spatial.residual,Fin.sum_univ_two]
  exact ((Pairable.linear hU.integrableOn_Icc hf).mul
    (hχ.continuous_deriv (by simp)).neg).add
      ((((hdir 0).add (hdir 1)).sub (Pairable.linear (hF.integrable (by norm_num)) hf)).mul
        hχ.continuous)

end LocalizedBoundary.Free
