module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.Linearised.Velocity
public import Planar.InteriorProof.TransportWall
public import FlowAnalysis.GlobalVectorCalculus

/-! # A time-dependent multiple of an arbitrary smooth tangent stream field

The amplitude is signed. Its primitive reparametrises the whole group,
so no division by the amplitude is needed, even at reversal times.
-/
@[expose] public noncomputable section
namespace Planar.Linearised.Wall
open MeasureTheory Set LocalizedBoundary LocalizedBoundary.Spatial
open FlowAnalysis.GlobalVectorCalculus (planarCurl planarCurl_contDiff)
open Planar.Interior.Transport
open scoped ContDiff InnerProductSpace
variable {S : ℝ} {Ω Γ : Set Plane} {ψ : Plane → ℝ}
local notation "I" => Time S
local notation "μΩ" => volume.restrict Ω
set_option maxHeartbeats 1500000

/-- Flow, including the particle ODE at both ends of the time interval. -/
theorem stream_flow (dom : Domain Ω Γ) (hS : 0 ≤ S) (hs : ContDiff ℝ ∞ ψ)
    (hw : ∀ x ∈ frontier Ω, ψ x = 0) (a : C(I,ℝ)) :
    ∃ F : Flow S (volume.restrict Ω), (∀ s t, MapsTo (F.Φ t s) Ω Ω) ∧
      ∀ (s : I) (x : Plane), x ∈ Ω → ∃ z : ℝ → Plane, ∀ t : I,
        z t = F.Φ t s x ∧ HasDerivAt z (a t • Extension.field ψ (z t)) t := by
  obtain ⟨g⟩ := Extension.exists_extension dom.bounded.closure ψ hs
  let b := fun t => a (projIcc 0 S hS t)
  have hb : Continuous b := a.continuous.comp continuous_projIcc
  let A := fun t => ∫ r in (0:ℝ)..t, b r
  have hd (t : ℝ) : HasDerivAt A (b t) t :=
    intervalIntegral.integral_hasDerivAt_right (hb.intervalIntegrable 0 t)
      (hb.stronglyMeasurableAtFilter _ _) hb.continuousAt
  have hc : Continuous A := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  let P : C(I × I,C(Plane,Plane)) :=
    ContinuousMap.curry (⟨fun p => g.Φ (A p.1.1 - A p.1.2) p.2,
      g.joint.continuous.comp (((hc.comp (continuous_subtype_val.comp continuous_fst.fst)).sub
        (hc.comp (continuous_subtype_val.comp continuous_fst.snd))).prodMk continuous_snd)⟩ :
        C((I × I) × Plane,Plane))
  let F : Flow S (volume.restrict Ω) := {
    time := hS
    Φ t s := P (t,s)
    joint := P.continuous
    area t s := volume_preserving dom g hs hw (A t - A s)
    identity t x := by
      change g.Φ (A t - A t) x = x
      rw [sub_self,g.identity]
    compose t r s x := by
      change g.Φ (A t - A r) (g.Φ (A r - A s) x) = g.Φ (A t - A s) x
      rw [← g.group,sub_add_sub_cancel] }
  refine ⟨F,fun s t => preserves dom g hs hw (A t - A s),fun s x hx => ?_⟩
  refine ⟨fun r => g.Φ (A r - A s) x,fun t => ⟨rfl,?_⟩⟩
  have he := (g.curve x (A t - A s)).scomp (t:ℝ) ((hd t).sub_const (A s))
  change HasDerivAt (fun r => g.Φ (A r - A s) x) (b t • g.Z (g.Φ (A t - A s) x)) t at he
  rw [g.agree _ (subset_closure (preserves dom g hs hw _ hx)),
    show b t = a t by simp [b,projIcc_of_mem hS t.property]] at he
  exact he

def streamCurl (ψ : Plane → ℝ) (a : C(I,ℝ)) (t : I) :=
  a t • planarCurl (Extension.field ψ)

theorem streamCurl_eq (a : C(I,ℝ)) (t : I) :
    streamCurl ψ a t = planarCurl (a t • Extension.field ψ) := by
  funext x
  let u := Extension.field ψ
  change a t • (fderiv ℝ (fun y => (u y).2) x (1,0) - fderiv ℝ (fun y => (u y).1) x (0,1)) =
    fderiv ℝ (a t • (fun y => (u y).2)) x (1,0) - fderiv ℝ (a t • (fun y => (u y).1)) x (0,1)
  rw [fderiv_const_smul_field,fderiv_const_smul_field,smul_sub]
  rfl

theorem streamCurl_continuous (hs : ContDiff ℝ ∞ ψ) (a : C(I,ℝ)) :
    Continuous (fun z : I × Plane => gradient (streamCurl ψ a z.1) z.2) := by
  have hg := (smooth_gradient (planarCurl_contDiff (Extension.field_smooth hs))).continuous
  refine ((a.continuous.comp continuous_fst).smul (hg.comp continuous_snd)).congr ?_
  intro z
  ext i
  fin_cases i <;> simp [streamCurl,gradient_zero,gradient_one,fderiv_const_smul_field]

/-- The physical transport and the nonlocal term are constructed together.
Every continuous L² source is allowed, with an arbitrary starting time. -/
theorem stream_evolution (dom : Domain Ω Γ) (hS : 0 ≤ S) (hs : ContDiff ℝ ∞ ψ)
    (hw : ∀ x ∈ frontier Ω, ψ x = 0) (a : C(I,ℝ)) :
    ∃ (F : Flow S (volume.restrict Ω)) (N : Perturbation S (Scalar Ω)),
      (∀ s t, MapsTo (F.Φ t s) Ω Ω) ∧
      (∀ (s : I) (x : Plane), x ∈ Ω → ∃ z : ℝ → Plane, ∀ t : I,
        z t = F.Φ t s x ∧ HasDerivAt z (a t • Extension.field ψ (z t)) t) ∧
      (∀ t w, ⇑(N.op t w) =ᵐ[μΩ] fun x =>
        ⟪gradient (planarCurl (a t • Extension.field ψ)) x,curlVelocity dom w x⟫_ℝ) ∧
      (∀ x g s, ∃! w, F.transport.Mild N x g s w) ∧
      (∀ (w : Scalar Ω) (s t : I), (∫ x in Ω, F.transport.run N w 0 (s,t) x) =
        ∫ x in Ω, w x) := by
  obtain ⟨F,hi,hf⟩ := stream_flow dom hS hs hw a
  obtain ⟨N,hN⟩ := exists_perturbation dom _ (streamCurl_continuous hs a)
  refine ⟨F,N,hi,hf,?_,?_,?_⟩
  · simpa only [streamCurl_eq] using hN
  · exact fun x g s => ⟨_,F.transport.equation_A_17 N x g s,
      fun _ h => h.unique (F.transport.equation_A_17 N x g s)⟩
  · have hq := planarCurl_contDiff (Extension.field_smooth hs)
    have hr (r : I) : ContDiff ℝ ∞ (streamCurl ψ a r) := contDiff_const.smul hq
    exact preserved_integral dom F _ N hN hr

end Planar.Linearised.Wall
