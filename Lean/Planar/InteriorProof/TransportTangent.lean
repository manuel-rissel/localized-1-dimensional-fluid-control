module

public import Planar.InteriorProof.TransportTests

/-! # Initial velocity and localization of the bounded perturbation -/

@[expose] public noncomputable section
namespace Planar.Interior.Transport
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology ContDiff

variable {Ω Γ D : Set Plane} {dom : Domain Ω Γ} {ψ : Plane → ℝ}

theorem Pull.initial (p : Pull Ω ψ) (x : Plane) (hx : x ∈ Ω) :
    ∃ L : ℝ × Plane →L[ℝ] Plane,
      HasStrictFDerivAt (fun z : ℝ × Plane => p.g.Φ z.1 z.2) L (0,x) ∧
        ∀ a v, L (a,v) = a • Extension.field ψ x + v := by
  let F := fun z : ℝ × Plane => p.g.Φ z.1 z.2
  let L := fderiv ℝ F (0,x)
  have h : HasStrictFDerivAt F L (0,x) :=
    p.g.joint.contDiffAt.hasStrictFDerivAt (by simp)
  refine ⟨L,h,?_⟩
  intro a v
  have h₁ : L (1,0) = Extension.field ψ x := by
    have hi : HasDerivAt (fun s : ℝ => (s,x)) (1,(0:Plane)) 0 :=
      (hasDerivAt_id' 0).prodMk (hasDerivAt_const 0 x)
    have hj := h.hasFDerivAt.comp_hasDerivAt 0 hi
    have hc := p.g.curve x 0
    rw [p.g.identity,p.g.agree _ (subset_closure hx)] at hc
    exact hj.unique hc
  have h₂ : L (0,v) = v := by
    have hi : HasDerivAt (fun s : ℝ => ((0:ℝ),x+s • v)) (0,v) 0 := by
      have hs := (hasDerivAt_const (0:ℝ) x).add ((hasDerivAt_id' 0).smul_const v)
      rw [one_smul,zero_add] at hs
      exact (hasDerivAt_const 0 (0:ℝ)).prodMk hs
    have h' : HasFDerivAt F L ((0:ℝ),x+(0:ℝ) • v) := by
      simpa using h.hasFDerivAt
    have hcomp := h'.comp_hasDerivAt 0 hi
    have hs := (hasDerivAt_const (0:ℝ) x).add ((hasDerivAt_id' 0).smul_const v)
    rw [one_smul,zero_add] at hs
    simp only [Function.comp_def,F,p.g.identity] at hcomp
    exact hcomp.unique hs
  rw [show (a,v) = a • ((1,0) : ℝ × Plane) + (0,v) by simp,map_add,map_smul,h₁,h₂]

theorem local_correction (u : tests dom D) {C : Scalar Ω →L[ℝ] Scalar Ω}
    (hC : ∀ f : Scalar Ω,
      ⇑(C f) =ᵐ[volume.restrict Ω] fun x => fderiv ℝ (planarLap (Tests.stream u)) x
        (vectorEquiv.symm (val Ω (reconstruction dom.curl_bijective f) x))) (f : Scalar Ω) :
    ∀ᵐ x ∂volume.restrict Ω, x ∉ D → C f x = 0 := by
  filter_upwards [hC f,ae_restrict_mem dom.isOpen.measurableSet] with x ht hx hn
  have h : planarLap (Tests.stream u) =ᶠ[𝓝 x] Tests.ζ u := by
    filter_upwards [dom.isOpen.mem_nhds hx] with y hy using Tests.laplacian u y hy
  have hh : x ∉ tsupport (Tests.ζ u) := fun hm => hn (Tests.support u hm)
  rw [ht,h.fderiv_eq,fderiv_of_notMem_tsupport ℝ hh]
  rfl

end Planar.Interior.Transport
