module
public import Boundary.SquareNorm
public import PDE.Spaces.Sobolev.Calculus.Product.FirstOrder
public import PDE.Spaces.Sobolev.Localization.Cutoff.ZeroBoundary

/-!
# The weak derivative of a square

Given a smooth compactly supported test φ, the product φv belongs to
H¹₀. Integrating by parts against this product gives the chain rule for
v². Both terms are integrable by the L² bounds, even when v is unbounded.
-/

@[expose] public noncomputable section
namespace LocalizedBoundary
open Spatial MeasureTheory Filter SobolevSpace SobolevSpace.GraphSpace
open PDE (iteratedPartialDeriv)
open scoped Sobolev InnerProductSpace

variable {Ω : Set Vec}

/-- The chain rule at the endpoint H¹ → W¹,¹, with no regularity
hypothesis on the boundary. -/
theorem square_weak (ho : IsOpen Ω) (v : Vec → ℝ) (G : Vec → Vec)
    (hv : MemLp v 2 (volume.restrict Ω)) (hG : MemLp G 2 (volume.restrict Ω))
    (hd : ∀ i, HasWeakDerivativeOn Ω [i] v (fun x => G x i)) (i : Fin 2) :
    HasWeakDerivativeOn Ω [i] (fun x => v x ^ 2) (fun x => 2 * v x * G x i) := by
  obtain ⟨U,hU,hDU⟩ := exists_of_weakGradient hv hG hd
  let f := U.val (baseIndex 2 1)
  let g := U.val (singleDerivIndex 2 i)
  have hf : ⇑f =ᵐ[domainMeasure 2 Ω] v := hU
  have hg : ⇑g =ᵐ[domainMeasure 2 Ω] (fun x => G x i) := by
    filter_upwards [wkpGradientCLM_apply_ae U,hDU] with x hx hx'
    exact (hx i).symm.trans (congrArg (fun z : Vec => z i) hx')
  have hgi : MemLp (fun x => G x i) 2 (domainMeasure 2 Ω) := (Lp.memLp g).ae_eq hg
  have hvv : MemLp (fun x => v x ^ 2) 1 (domainMeasure 2 Ω) := by
    simp only [sq]
    exact hv.fun_mul hv
  have hvg : MemLp (fun x => 2 * v x * G x i) 1 (domainMeasure 2 Ω) :=
    (hv.const_mul (2:ℝ)).fun_mul hgi
  refine ⟨memLp_locallyIntegrableOn_domain hvv le_rfl,
    memLp_locallyIntegrableOn_domain hvg le_rfl,fun φ hφ => ?_⟩
  let W : H¹₀(Ω) := ⟨cutoffCLM φ U, cutoffCLM_mem_H10 ho φ hφ U⟩
  have hparts := weakDerivative_integrationByParts_H10 i f g
    ((hd i).congr_ae hf.symm hg.symm) W
  let d := iteratedPartialDeriv (n := 2) [i] φ.toFun
  have hb : ⇑(baseCoordCLM W) =ᵐ[domainMeasure 2 Ω] (fun x => φ.toFun x * f x) :=
    cutoffCLM_base_apply_ae φ U
  have hw : ⇑(derivCoordCLM i W) =ᵐ[domainMeasure 2 Ω]
      (fun x => φ.toFun x * g x + d x * f x) :=
    cutoffCLM_singleDeriv_apply_ae φ U i
  let A (x : Vec) := v x ^ 2 * d x
  let B (x : Vec) := (φ.toFun x * v x) * G x i
  have hB : Integrable B (domainMeasure 2 Ω) := by
    have hm : MemLp (fun x => φ.toFun x * v x) 2 (domainMeasure 2 Ω) := by
      apply (Lp.memLp (baseCoordCLM W)).ae_eq
      filter_upwards [hb,hf] with x hx hy
      rw [hx,hy]
    exact hm.integrable_mul hgi
  have hA : Integrable A (domainMeasure 2 Ω) := by
    have hm : MemLp d ⊤ (domainMeasure 2 Ω) :=
      (PDE.contDiff_top_iteratedPartialDeriv φ.contDiff [i]).continuous
        |>.memLp_top_of_hasCompactSupport (iteratedPartialDeriv_hasCompactSupport φ [i]) _
    exact memLp_one_iff_integrable.mp (hvv.fun_mul hm)
  have hleft : ⟪f,derivCoordCLM i W⟫_ℝ = ∫ x, A x + B x ∂domainMeasure 2 Ω := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf,hg,hw] with x hx hy hz
    simp only [hz,hx,hy,A,B,RCLike.inner_apply,conj_trivial]
    ring
  have hright : ⟪g,baseCoordCLM W⟫_ℝ = ∫ x, B x ∂domainMeasure 2 Ω := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf,hg,hb] with x hx hy hz
    simp only [hz,hx,hy,B,RCLike.inner_apply,conj_trivial]
  rw [hleft,hright,integral_add hA hB] at hparts
  have he (x : Vec) : 2 * v x * G x i * φ.toFun x = 2 * B x := by unfold B; ring
  simp only [he,List.length_singleton,pow_one,integral_const_mul]
  change (∫ x, A x ∂domainMeasure 2 Ω) = _
  linarith only [hparts]

/-- The square lies in the first-order L¹ graph space, with a bound
that keeps one factor of the L² norm of the original function. -/
theorem square_graph (ho : IsOpen Ω) (v : Vec → ℝ) (G : Vec → Vec)
    (hv : MemLp v 2 (volume.restrict Ω)) (hG : MemLp G 2 (volume.restrict Ω))
    (hd : ∀ i, HasWeakDerivativeOn Ω [i] v (fun x => G x i)) :
    ∃ U : W^{1,1}(Ω), baseRepresentative U =ᵐ[volume.restrict Ω] (fun x => v x ^ 2) ∧
      ‖U‖ ≤ 4 * (eLpNorm v 2 (volume.restrict Ω)).toReal *
        ((eLpNorm v 2 (volume.restrict Ω)).toReal + (eLpNorm G 2 (volume.restrict Ω)).toReal) :=
  square_norm v G hv hG (square_weak ho v G hv hG hd)

end LocalizedBoundary
