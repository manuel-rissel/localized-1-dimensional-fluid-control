module
public import Boundary.Background

/-!
# Pairings in the momentum equation

Multiplication of one velocity component by a bounded vector field is
linear on L². The stress is thus a sum of L² inner products. This also
justifies integrating the momentum residual term by term.
-/
@[expose] public noncomputable section
namespace LocalizedBoundary
open Spatial Set MeasureTheory
open scoped ContDiff InnerProductSpace

private theorem stress_component {Ω : Set Plane} {ψ : Plane → Vec}
    (hψ : Continuous ψ) (hk : HasCompactSupport ψ) (i : Fin 2) :
    ∃ M : H Ω →ₗ[ℝ] H Ω, ∀ u v : H Ω,
      IntegrableOn (fun x => u x i * ⟪v x,ψ x⟫_ℝ) Ω ∧
      (∫ x in Ω, u x i * ⟪v x,ψ x⟫_ℝ) = ⟪v,M u⟫_ℝ := by
  obtain ⟨m,_,hm⟩ := Free.multiplier Ω i hψ hk
  have ha (u v : H Ω) : m (u + v) = m u + m v := by
    apply Lp.ext
    filter_upwards [hm (u + v),Lp.coeFn_add u v,Lp.coeFn_add (m u) (m v),hm u,hm v]
      with x hv h₁ h₂ h₃ h₄
    rw [hv,h₁,h₂,Pi.add_apply,Pi.add_apply,h₃,h₄,PiLp.add_apply,add_smul]
  have hs (r : ℝ) (u : H Ω) : m (r • u) = r • m u := by
    apply Lp.ext
    filter_upwards [hm (r • u),Lp.coeFn_smul r u,Lp.coeFn_smul r (m u),hm u]
      with x hv h₁ h₂ h₃
    rw [hv,h₁,h₂,Pi.smul_apply,Pi.smul_apply,h₃,PiLp.smul_apply,smul_eq_mul,smul_smul]
  refine ⟨⟨⟨m,ha⟩,hs⟩,?_⟩
  intro u v
  have he : (fun x => u x i * ⟪v x,ψ x⟫_ℝ) =ᵐ[volume.restrict Ω]
      fun x => ⟪v x,m u x⟫_ℝ := by
    filter_upwards [hm u] with x hx
    rw [hx,real_inner_smul_right]
  exact ⟨(L2.integrable_inner (𝕜 := ℝ) v (m u)).congr he.symm,
    (integral_congr_ae he).trans (L2.inner_def _ _).symm⟩

theorem residual_pair {Ω : Set Plane} (ν : ℝ) (j : H1 Ω) (f : H Ω)
    {φ : Plane → Vec} (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ)
    (χ : ℝ → ℝ) (t : ℝ) :
    (∫ x in Ω, residual ν (j.val 0) j f φ χ t x) =
      -deriv χ t * forcePair (j.val 0) φ + χ t *
        (ν * viscousPair j.val φ - stressPair (j.val 0) (j.val 0) φ - forcePair f φ) := by
  have hf : MemLp φ 2 (volume.restrict Ω) := hφ.continuous.memLp_of_hasCompactSupport hk
  let V (i : Fin 2) (x : Plane) := ⟪j.val i.succ x, fderiv ℝ φ x (axis i)⟫_ℝ
  let W (i : Fin 2) (x : Plane) := j.val 0 x i * ⟪j.val 0 x, fderiv ℝ φ x (axis i)⟫_ℝ
  have hD (i : Fin 2) := (hφ.continuous_fderiv (by simp)).clm_apply (continuous_const (y := axis i))
  have hv (i : Fin 2) : IntegrableOn (V i) Ω :=
    (Free.velocity_pairing ((hD i).memLp_of_hasCompactSupport (hk.fderiv_apply ℝ _)) _).1
  have hw (i : Fin 2) : IntegrableOn (W i) Ω := by
    obtain ⟨_,h⟩ := stress_component (Ω := Ω) (hD i) (hk.fderiv_apply ℝ _) i
    exact (h _ _).1
  have hsum := integrable_finsetSum Finset.univ fun i _ => ((hv i).const_mul ν).sub' (hw i)
  unfold Spatial.residual forcePair viscousPair stressPair
  rw [integral_add ((Free.velocity_pairing hf (j.val 0)).1.const_mul _)
      ((hsum.sub' (Free.velocity_pairing hf f).1).const_mul _),
    integral_const_mul,integral_const_mul,integral_sub hsum (Free.velocity_pairing hf f).1,
    integral_finsetSum _ (fun i _ => ((hv i).const_mul ν).sub' (hw i)),
    Finset.mul_sum,← Finset.sum_sub_distrib]
  simp only [integral_sub ((hv _).const_mul ν) (hw _),integral_const_mul,V,W]

theorem pair_forms {Ω : Set Plane} {φ : Plane → Vec}
    (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) :
    ∃ (A : H Ω →ₗ[ℝ] ℝ) (B : Jet Ω →ₗ[ℝ] ℝ) (C : H Ω →ₗ[ℝ] H Ω →ₗ[ℝ] ℝ),
      (∀ v, A v = forcePair v φ) ∧ (∀ j, B j = viscousPair j φ) ∧
      (∀ u v, C u v = stressPair u v φ) := by
  have hf : MemLp φ 2 (volume.restrict Ω) := hφ.continuous.memLp_of_hasCompactSupport hk
  have hD (i : Fin 2) := (hφ.continuous_fderiv (by simp)).clm_apply (continuous_const (y := axis i))
  have hd (i : Fin 2) : MemLp (fun x => fderiv ℝ φ x (axis i)) 2 (volume.restrict Ω) :=
    (hD i).memLp_of_hasCompactSupport (hk.fderiv_apply ℝ _)
  choose M hM using fun i => stress_component (Ω := Ω) (hD i) (hk.fderiv_apply ℝ _) i
  let A : H Ω →ₗ[ℝ] ℝ :=
    { toFun := fun u => ⟪u,hf.toLp φ⟫_ℝ
      map_add' := by intros; rw [inner_add_left]
      map_smul' := by intros; rw [real_inner_smul_left]; rfl }
  let B : Jet Ω →ₗ[ℝ] ℝ :=
    { toFun := fun j => ∑ i : Fin 2, ⟪j i.succ,(hd i).toLp _⟫_ℝ
      map_add' := by intros; simp only [PiLp.add_apply,inner_add_left,Finset.sum_add_distrib]
      map_smul' := by intros; simp only [PiLp.smul_apply,real_inner_smul_left,RingHom.id_apply,
        smul_eq_mul,Finset.mul_sum] }
  let C := LinearMap.mk₂ ℝ (fun u v : H Ω => ∑ i : Fin 2, ⟪v,M i u⟫_ℝ)
    (by intros; simp only [map_add,inner_add_right,Finset.sum_add_distrib])
    (by intros; simp only [map_smul,real_inner_smul_right,smul_eq_mul,Finset.mul_sum])
    (by intros; simp only [inner_add_left,Finset.sum_add_distrib])
    (by intros; simp only [real_inner_smul_left,smul_eq_mul,Finset.mul_sum])
  refine ⟨A,B,C,fun v => (Free.velocity_pairing hf v).2.symm,?_,?_⟩
  · exact fun j => Finset.sum_congr (s₁ := Finset.univ (α := Fin 2)) rfl fun i _ =>
      (Free.velocity_pairing (hd i) (j i.succ)).2.symm
  · exact fun u v => Finset.sum_congr (s₁ := Finset.univ (α := Fin 2)) rfl fun i _ =>
      (hM i u v).2.symm

end LocalizedBoundary
