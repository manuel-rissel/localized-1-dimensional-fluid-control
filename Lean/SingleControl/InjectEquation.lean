module
public import SingleControl.InjectSolve
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The vorticity equation during injection -/
@[expose] public noncomputable section
namespace SingleControl.Injection
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1200000

variable {Ω Γ : Set Plane} {S M R K A B : ℝ} {x y : Scalar Ω}
  {F G J : ℝ → H Ω} {z w P : ℝ → Scalar Ω}
local notation "τ" => volume.restrict (Icc (0:ℝ) S)
local notation "μ" => volume.restrict Ω

variable {f : ℝ → Plane → ℝ}

theorem flux_add (hz : WeakFlux S z F) (hw : WeakFlux S w G)
    (hf : MemLp F 2 τ) (hg : MemLp G 2 τ) : WeakFlux S (z+w) (F+G) := by
  intro v t ht
  have hi {J : ℝ → H Ω} (hj : MemLp J 2 τ) : IntervalIntegrable J volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      (IntegrableOn.mono_set (t := Icc 0 S) (hj.integrable (by norm_num)) (Icc_subset_Icc_right ht.2))
  have he : (z+w) t - (z+w) 0 = (z t - z 0) + (w t - w 0) := by
    simp only [Pi.add_apply]
    abel
  rw [he,inner_add_right,hz v t ht,hw v t ht]
  simp only [Pi.add_apply,intervalIntegral.integral_add (hi hf) (hi hg),inner_add_right]

theorem trace_add {u v : Scalar Ω} {D E : H Ω} {φ : Plane → ℝ}
    (hu : LiftGraph u D φ) (hv : DirichletGraph v E) : LiftGraph (u+v) (D+E) φ := by
  obtain ⟨hs,q,G,hg,hq,hG⟩ := hu
  refine ⟨hs,q+v,G+E,?_,?_,?_⟩
  · obtain ⟨a,ha,ha'⟩ := hg
    obtain ⟨b,hb,hb'⟩ := hv
    exact ⟨fun n => a n+b n,ha.add hb,(ha'.add hb').congr (fun n => (map_add _ _ _).symm)⟩
  · filter_upwards [hq,Lp.coeFn_add u v,Lp.coeFn_add q v] with x hx h₁ h₂
    rw [h₁,h₂,Pi.add_apply,Pi.add_apply,hx]
    abel
  · filter_upwards [hG,Lp.coeFn_add D E,Lp.coeFn_add G E] with x hx h₁ h₂
    rw [h₁,h₂,Pi.add_apply,Pi.add_apply,hx]
    abel

theorem transport_add (l : VelocityInterpolation Ω K) {q r : Scalar Ω}
    (hq : MemLp ⇑q 4 μ) (hr : MemLp ⇑r 4 μ) (u v : X Ω) :
    advect (u+v) (q+r) =
      (advect u q + advect u r) + (advect v q + advect v r) := by
  have hs : MemLp ⇑(q+r) 4 μ := (hq.add hr).ae_eq (Lp.coeFn_add _ _).symm
  apply Lp.ext
  filter_upwards [product_ae l (u+v) hs,product_ae l u hq,product_ae l u hr,
    product_ae l v hq,product_ae l v hr,Lp.coeFn_add q r,Lp.coeFn_add (val Ω u) (val Ω v),
    Lp.coeFn_add (advect u q + advect u r) (advect v q + advect v r),
    Lp.coeFn_add (advect u q) (advect u r),Lp.coeFn_add (advect v q) (advect v r)]
    with x h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀
  rw [h₁,h₈,Pi.add_apply,h₉,h₁₀,map_add,h₆,h₇]
  simp only [Pi.add_apply,h₂,h₃,h₄,h₅,add_smul,smul_add]

/-- This equation has zero normal velocity, a prescribed vorticity
trace f, viscosity one and the original body force F. -/
structure Vorticity (dom : Domain Ω Γ) (S : ℝ) (x : Scalar Ω) (F : ℝ → H Ω)
    (f : ℝ → Plane → ℝ) (z : ℝ → Scalar Ω) (G : ℝ → H Ω) : Prop where
  initial : z 0 = x
  continuous : ContinuousOn z (Icc 0 S)
  gradient : ∀ᵐ t ∂volume.restrict (Icc (0:ℝ) S), LiftGraph (z t) (G t) (f t)
  dissipation : MemLp G 2 (volume.restrict (Icc 0 S))
  flux : MemLp (fun t => curlFlux 1 (velocity dom z t) (G t) (F t)) 2
    (volume.restrict (Icc 0 S))
  equation : WeakFlux S z (fun t => curlFlux 1 (velocity dom z t) (G t) (F t))

theorem assemble (dom : Domain Ω Γ) (l : VelocityInterpolation Ω K)
    (hp : WallPath 1 S 0 P G f) (h₀ : P 0 = 0) (hm : Mixed S B P)
    (p : HeatPath 1 S x J) (hj : MemLp J 2 τ)
    (he : J =ᵐ[τ] rhs dom P p.z F) :
    Vorticity dom S x F f (P+p.z) (G+p.G) := by
  let D (t : ℝ) := (0 : H Ω) - (1:ℝ) • G t
  let E (t : ℝ) := J t - (1:ℝ) • p.G t
  have hd : MemLp D 2 τ := hp.flux
  have hE : MemLp E 2 τ := hj.sub (p.dissipation.const_smul (1:ℝ))
  have ha : (D+E) =ᵐ[τ] fun t =>
      curlFlux 1 (velocity dom (P+p.z) t) ((G+p.G) t) (F t) := by
    filter_upwards [hm.fourth,p.gradient,he] with t h₁ h₂ h₃
    have ht := transport_add l h₁ h₂.memLp (velocity dom P t) (velocity dom p.z t)
    have hv : velocity dom (P+p.z) t = velocity dom P t + velocity dom p.z t := map_add _ _ _
    have hc : curl Ω (velocity dom (P+p.z) t) = P t+p.z t := curl_reconstruction _ _
    simp only [Pi.add_apply,D,E]
    rw [h₃,curlFlux,hc,hv,ht]
    simp only [rhs,nonlinear,load,Pi.add_apply,one_smul]
    abel
  exact ⟨by simp [h₀,p.initial],hp.continuous.add p.continuous,
    (hp.gradient.and p.gradient).mono (fun t h => trace_add h.1 h.2),
    hp.dissipation.add p.dissipation,(hd.add hE).ae_eq ha,
    (flux_add hp.equation p.equation hd hE).congr_flux ha⟩

end SingleControl.Injection
