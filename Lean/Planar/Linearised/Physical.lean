module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.Linearised.Moving
public import Planar.Linearised.Material
public import Planar.Linearised.Polarization

/-! # The L² linearised vorticity equation in a bounded fluid domain

The input is the jointly smooth velocity with its divergence and normal
boundary conditions. The flow, its invariant measure and the bounded
nonlocal operator are outputs of the construction.
-/
@[expose] public noncomputable section
namespace Planar.Linearised.Wall
open MeasureTheory Set Filter LocalizedBoundary LocalizedBoundary.Spatial
open Planar.Interior.WallFlow
open FlowAnalysis.GlobalVectorCalculus (planarCurl planarCurl_contDiff)
open FlowAnalysis.PhysicalStress (directional)
open scoped ContDiff InnerProductSpace
variable {Ω Γ : Set Plane} {V : ℝ → Plane → Plane} {S : ℝ}
local notation "I" => Time S
local notation "μΩ" => volume.restrict Ω
set_option maxHeartbeats 1800000

private theorem spatial_derivative {f : ℝ → Plane → ℝ} (hf : ContDiff ℝ ∞ (Function.uncurry f))
    (e : Plane) : ContDiff ℝ ∞ (fun p : ℝ × Plane => fderiv ℝ (f p.1) p.2 e) := by
  have hd := (hf.fderiv_right (m := ∞) (by simp)).clm_apply (contDiff_const (c := ((0:ℝ),e)))
  suffices (fun p : ℝ × Plane => fderiv ℝ (f p.1) p.2 e) = (fun p => fderiv ℝ (Function.uncurry f) p (0,e)) by
    rw [this]
    exact hd
  apply funext
  rintro ⟨t,x⟩
  have he := (hf.differentiable (by simp) (t,x)).hasFDerivAt.comp x
    ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id (𝕜 := ℝ) x))
  exact (congrArg (fun L : Plane →L[ℝ] ℝ => L e) he.fderiv)

theorem moving_curl (hv : ContDiff ℝ ∞ (Function.uncurry V)) :
    ContDiff ℝ ∞ (fun p : ℝ × Plane => planarCurl (V p.1) p.2) :=
  (spatial_derivative (f := fun r x => (V r x).2) hv.snd (1,0)).sub
    (spatial_derivative (f := fun r x => (V r x).1) hv.fst (0,1))

theorem moving_gradient (hv : ContDiff ℝ ∞ (Function.uncurry V)) :
    Continuous (fun p : I × Plane => gradient (planarCurl (V p.1)) p.2) := by
  have hc (e : Plane) := (spatial_derivative (f := fun r => planarCurl (V r))
    (moving_curl hv) e).continuous.comp ((continuous_subtype_val.comp
      (continuous_fst : Continuous (Prod.fst (α := I) (β := Plane)))).prodMk continuous_snd)
  exact ((hc (1,0)).smul continuous_const).add ((hc (0,1)).smul continuous_const)

structure Operators (dom : Domain Ω Γ) (V : ℝ → Plane → Plane) (S : ℝ) where
  flow : Flow S (volume.restrict Ω)
  inside : ∀ s t, MapsTo (flow.Φ t s) Ω Ω
  motion : ℝ → ℝ → Plane → Plane
  smooth : ContDiff ℝ ∞ (fun p : (ℝ × ℝ) × Plane => motion p.1.1 p.1.2 p.2)
  agrees : ∀ t s : Time S, ⇑(flow.Φ t s) = motion t s
  trajectory : ∀ t s : Time S, ∀ x ∈ Ω,
    HasDerivAt (fun r => motion r s x) (V t (motion t s x)) t
  jacobian : ∀ t s : Time S, ∀ x ∈ Ω, (fderiv ℝ (motion t s) x).det = 1
  N : Perturbation S (Scalar Ω)
  formula : ∀ t w, ⇑(N.op t w) =ᵐ[volume.restrict Ω] fun x =>
    ⟪gradient (planarCurl (V t)) x,curlVelocity dom w x⟫_ℝ

theorem moving_operators (dom : Domain Ω Γ) (hS : 0 ≤ S)
    (hv : ContDiff ℝ ∞ (Function.uncurry V)) (ht : Tangent dom S V)
    (hd : ∀ r ∈ Icc 0 S, ∀ x ∈ Ω, FlowAnalysis.PhysicalStress.divergence (V r) x = 0) :
    Nonempty (Operators dom V S) := by
  obtain ⟨F,hi,Φ,hp,he,hg,hj⟩ := moving_flow dom hS hv ht hd
  obtain ⟨N,hN⟩ := exists_perturbation dom (fun r : I => planarCurl (V r)) (moving_gradient hv)
  exact ⟨⟨F,hi,Φ,hp,he,hg,hj,N,hN⟩⟩

variable {dom : Domain Ω Γ} (A : Operators dom V S)
namespace Operators

def solution (x : Scalar Ω) (g : C(I,Scalar Ω)) := A.flow.transport.run A.N x g

theorem existsUnique_mild (x : Scalar Ω) (g : C(I,Scalar Ω)) (s : I) :
    ∃! w, A.flow.transport.Mild A.N x g s w :=
  ⟨_,A.flow.transport.equation_A_17 A.N x g s,
    fun _ h => h.unique (A.flow.transport.equation_A_17 A.N x g s)⟩

theorem linearized_source_estimate (x : Scalar Ω) (g : C(I,Scalar Ω)) (s t : I) (hst : s ≤ t) :
    ‖A.solution x g (s,t)‖ ≤ Real.exp (A.N.bound*S) *
      (‖x‖ + ∫ r in (s:ℝ)..(t:ℝ), ‖g (A.flow.transport.clip r)‖) := by
  simpa only [solution,show A.flow.transport.bound = 1 from rfl,one_mul,mul_one] using
    A.flow.transport.linearized_source_estimate A.N x g s t hst

theorem integral (hv : ContDiff ℝ ∞ (Function.uncurry V)) (x : Scalar Ω) (s t : I) :
    (∫ y in Ω, A.solution x 0 (s,t) y) = ∫ y in Ω, x y :=
  preserved_integral dom A.flow (fun r : I => planarCurl (V r)) A.N A.formula
    (fun r => planarCurl_contDiff (hv.comp ((contDiff_const (c := (r:ℝ))).prodMk contDiff_id))) x s t

theorem common_support {B : Set Plane} (hc : IsCompact B) (hb : B ⊆ Ω)
    (hq : ∀ r : I, tsupport (planarCurl (V r)) ⊆ B)
    (x : Scalar Ω) (hx : Supported B x) (g : C(I,Scalar Ω)) (hg : ∀ r, Supported B (g r)) :
    ∃ D : Set Plane, IsCompact D ∧ D ⊆ Ω ∧ ∀ s t : I, Supported D (A.solution x g (s,t)) :=
  compact_support dom A.flow (fun r : I => planarCurl (V r)) A.N A.formula A.inside
    hc hb hq x hx g hg

end Operators
end Planar.Linearised.Wall
