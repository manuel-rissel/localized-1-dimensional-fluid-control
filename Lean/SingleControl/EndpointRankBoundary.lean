module
public import SingleControl.EndpointRankSegment

/-! # Analytic dependence for the wall endpoint -/

@[expose] public noncomputable section
namespace SingleControl.EndpointRank
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology ContDiff

variable [pa : GatePair] {Ω Γ : Set Plane} {a T ν : ℝ} {A B : Background Ω}
  {F : ℝ → H Ω} {x : H Ω} {v : X Ω} {d : Chart Ω Γ} {w : HarmonicLifts d}
  (l : TraceLifts w) (hA : A.j = l.velocity.first)
  (hB : B.j.val = l.velocity.second.val + (reconstruction w.mean.dom.curl_bijective l.scalar.value).val)
  (m : Action A) (n : Action B) (p : Products w.mean.dom)

include hA hB m in
/-- Analytic evolution in the first-jet norm, retaining the exact drift,
the prescribed flux and the endpoint of the physical problem. -/
theorem lifted_analytic (hν : 0 < ν) (ha : 0 < a) (hat : a < T)
    (hf : MemLp F 2 (volume.restrict (Icc 0 T)))
    (hv : Endpoint d ν a x F (fun _ => 0) (fun _ => 0) (val Ω v)) :
    ∃ s : Coeff a T true → State Ω (T-a), AnalyticOnNhd ℝ s univ ∧
      (∀ c, Evolves p (sub_pos.mpr hat) ν (curl Ω v)
        (wallDrift w.mean.dom (sub_pos.mpr hat) n c)
        (wallForce (sub_pos.mpr hat) ν n ((Planar.FreeControl.shift hf ha.le le_rfl).toLp _) c)
        (s c)) ∧
      ∀ u : space a T true, Endpoint d ν T x F (fun _ => 0) (Wall.scale u.val)
        (val Ω (velocity w.mean.dom (sub_pos.mpr hat) (s (weaken a T true u)))) := by
  have ht := sub_pos.mpr hat
  let G := (Planar.FreeControl.shift hf ha.le le_rfl).toLp _
  choose j hj using weaken_surjective a T true
  choose s hs hr using lifted_endpoint l hA hB m n p hν ha hat hf hv
  have hu (z : Coeff a T true) :
      Evolves p ht ν (curl Ω v) (wallDrift w.mean.dom ht n z)
        (wallForce ht ν n G z) (s (j z)) := by
    simpa only [hj] using hs (j z)
  have han := evolution_analytic p ht hν (wallDrift_analytic w.mean.dom ht n)
    (wallForce_analytic ht ν n G) hu
  refine ⟨s ∘ j,han,hu,fun u => ?_⟩
  rw [Function.comp_apply,show j (weaken a T true u) = u from weaken_injective a T true (hj _)]
  exact hr u

end SingleControl.EndpointRank

namespace SingleControl.EndpointRank
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open Planar.ArcControl Planar.InletProof
open scoped Topology ContDiff

variable {Ω Γ : Set Plane} {a T ν : ℝ} {F : ℝ → H Ω} {x : H Ω}
  {c : Arcs Ω Γ} {φ : ℝ → ℝ}

/-- The restored endpoints have real analytic dependence on all smooth
zero-integral coefficients in the C¹ norm. -/
theorem wall_analytic (dom : Domain Ω Γ) (p : Densities c)
    (h : Inlet.Trace c φ) (hne : ∃ z, φ z ≠ 0)
    (hν : 0 < ν) (ha : 0 < a) (hat : a < T)
    (hx : x ∈ Solenoidal Ω) (hf : MemLp F 2 (volume.restrict (Icc 0 T))) :
    ∃ P : Coeff a T true → X Ω, AnalyticOnNhd ℝ P univ ∧
      ∀ u, wallEnd p φ ν a T x F u (P (weaken a T true u)) := by
  let pa : GatePair := Wall.pair p h hne
  obtain ⟨d,hd⟩ := c.aligned_chart dom
  have hΩ := Wall.whole_wall dom
  obtain ⟨w⟩ := hΩ.harmonic_lifts hΩ.dirichlet_solver hd.oriented hd.embedded
  obtain ⟨l⟩ := w.trace_lifts hΩ hd.oriented
  obtain ⟨A,B,hA,hB⟩ := l.backgrounds
  obtain ⟨m⟩ := A.action w.mean.dom
  obtain ⟨n⟩ := B.action w.mean.dom
  obtain ⟨u,hu⟩ := hΩ.free_prefix d hν (ha.trans hat) x hx F hf
  obtain ⟨k⟩ := products w.mean.dom
  obtain ⟨s,han,_,he⟩ := lifted_analytic l hA hB m n k hν ha hat hf (hu.2 a ⟨ha,hat.le⟩)
  let V := velocity w.mean.dom (sub_pos.mpr hat)
  exact ⟨V ∘ s,fun z hz => (V.analyticAt _).comp (han z hz),
    fun z => Wall.recover p h hne hd (he z)⟩

end SingleControl.EndpointRank
