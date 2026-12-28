module
public import SingleControl.WallReflectionJet

/-! # Covariance of the Navier–Stokes residual and its integrability -/

@[expose] public noncomputable section
namespace SingleControl.Reflection
open LocalizedBoundary LocalizedBoundary.Spatial MeasureTheory Set Filter
open Planar.ArcControl
open scoped InnerProductSpace ContDiff Topology

variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p : Densities c}
  {φ : ℝ → ℝ}

namespace Mirror
variable (S : Mirror)


private theorem viscous_invariant (u v d e : Vec) :
    ⟪S.L (S.mix 0 u v),d⟫_ℝ + ⟪S.L (S.mix 1 u v),e⟫_ℝ =
      ⟪u,S.L (S.mix 0 d e)⟫_ℝ + ⟪v,S.L (S.mix 1 d e)⟫_ℝ := by
  rw [S.self_adjoint,S.self_adjoint]
  simp only [mix,map_add,map_smul,inner_add_left,inner_add_right,real_inner_smul_left,
    real_inner_smul_right,S.coeff_symm 1 0]
  ring

private theorem convection_invariant (u d e : Vec) :
    S.L u 0 * ⟪S.L u,d⟫_ℝ + S.L u 1 * ⟪S.L u,e⟫_ℝ =
      u 0 * ⟪u,S.L (S.mix 0 d e)⟫_ℝ + u 1 * ⟪u,S.L (S.mix 1 d e)⟫_ℝ := by
  rw [S.self_adjoint,S.self_adjoint,S.coord u 0,S.coord u 1]
  simp only [mix,map_add,map_smul,inner_add_right,real_inner_smul_right,S.coeff_symm 1 0]
  ring

private theorem stress_invariant (ν : ℝ) (w u v d e : Vec) :
    (ν * ⟪S.L (S.mix 0 u v),d⟫_ℝ - S.L w 0 * ⟪S.L w,d⟫_ℝ) +
    (ν * ⟪S.L (S.mix 1 u v),e⟫_ℝ - S.L w 1 * ⟪S.L w,e⟫_ℝ) =
    (ν * ⟪u,S.L (S.mix 0 d e)⟫_ℝ - w 0 * ⟪w,S.L (S.mix 0 d e)⟫_ℝ) +
    (ν * ⟪v,S.L (S.mix 1 d e)⟫_ℝ - w 1 * ⟪w,S.L (S.mix 1 d e)⟫_ℝ) := by
  linear_combination ν * S.viscous_invariant u v d e - S.convection_invariant w d e

variable (hm : MeasurePreserving S.act (volume.restrict Ω) (volume.restrict Ω))

variable (h : MapsTo S.act Ω Ω)

theorem residual_ae (ν : ℝ) (w : H Ω) (u : H1 Ω) (F : H Ω)
    {f : Plane → Vec} (hf : ContDiff ℝ ∞ f) (χ : ℝ → ℝ) (t : ℝ) :
    residual ν (S.velocity hm w) (S.pullH1 hm h u) (S.velocity hm F) f χ t
      =ᵐ[volume.restrict Ω] residual ν w u F (S.reflectTest f) χ t ∘ S.act := by
  filter_upwards [S.velocity_ae hm w,S.velocity_ae hm F,
    S.jet_ae hm u.val 0,S.jet_ae hm u.val 1] with x hw hF h₀ h₁
  simp only [Spatial.residual,Fin.sum_univ_two,Function.comp_apply,S.test_deriv hf,S.act_twice]
  change _ + χ t * ((ν * ⟪S.jet hm u.val (0:Fin 2).succ x,_⟫_ℝ - _) +
    (ν * ⟪S.jet hm u.val (1:Fin 2).succ x,_⟫_ℝ - _) - _) = _
  rw [hw,hF,h₀,h₁,S.stress_invariant,S.self_adjoint,S.self_adjoint]
  simp only [reflectTest,S.act_twice]
  rfl

theorem momentum {ν T : ℝ} {U F : ℝ → H Ω} {u : ℝ → H1 Ω} (hh : Momentum ν T U u F) :
    Momentum ν T (fun t => S.velocity hm (U t)) (fun t => S.pullH1 hm h (u t))
      (fun t => S.velocity hm (F t)) := by
  intro f hf hk hs hd χ hχ hc ht
  have hd' (x : Plane) : divergence (S.reflectTest f) x = 0 :=
    (S.test_divergence hf x).trans (hd _)
  have hR := hh _ (S.test_smooth hf) (S.test_compact hk) (S.test_support h hs)
    hd' χ hχ hc ht
  let R (t : ℝ) := residual ν (U t) (u t) (F t) (S.reflectTest f) χ t
  let Q (t : ℝ) := residual ν (S.velocity hm (U t)) (S.pullH1 hm h (u t))
    (S.velocity hm (F t)) f χ t
  have he (t : ℝ) : Q t =ᵐ[volume.restrict Ω] R t ∘ S.act :=
    S.residual_ae hm h ν _ _ _ hf χ t
  have hi : (fun t => ∫ x in Ω, Q t x) = (fun t => ∫ x in Ω, R t x) := by
    funext t
    exact (integral_congr_ae (he t)).trans (hm.integral_comp S.spatialMap.measurableEmbedding (R t))
  refine ⟨?_,?_,?_⟩
  · filter_upwards [hR.1] with t hr
    exact (hm.integrable_comp_of_integrable hr).congr (he t).symm
  · exact hi.symm ▸ (show IntegrableOn (fun t => ∫ x in Ω, R t x) (Ioo 0 T) from hR.2.1)
  · exact (congrArg (fun g : ℝ → ℝ => ∫ s in Ioo 0 T, g s) hi).trans hR.2.2


end Mirror
end SingleControl.Reflection
