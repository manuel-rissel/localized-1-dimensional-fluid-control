module
public import Boundary.PassageSupport
public import Boundary.SmoothCutoff

/-!
# A compact smooth extension of the backward test

On the extended image the test is a smooth function of the two inverse
coordinates. Only its values over the contracted terminal support matter.
A cutoff there preserves the formula in the fluid and keeps the support
on the wall strictly inside the inlet.
-/
@[expose] public section

variable [spatialPair : LocalizedBoundary.GatePair]

noncomputable section
namespace LocalizedBoundary
open Set Spatial
open scoped ContDiff

variable {Ω Γ : Set Plane} {c : Chart Ω Γ}

theorem PotentialData.transport_test (d : PotentialData c) (S : ℝ) (φ : TestSpace Ω) :
    ∃ p : ℝ × Plane → ℝ, ContDiff ℝ ∞ p ∧ HasCompactSupport p ∧
      (∀ t, ∀ z ∈ frontier Ω, (t,z) ∈ tsupport p → z ∈ c.ξ '' Ioo 1 2) ∧
      ∀ t ∈ Icc 0 S, ∀ r ∈ d.steady.region,
        p (t,Transit.entrance d.steady.Φ c.ξ r) =
          adjointTrace d.steady S φ (t-r.1,r.2) := by
  obtain ⟨V,B,ho,hΩ,hi,hw,hb,hinv⟩ := d.inlet_inverse
  obtain ⟨ha,K,hk,hsub,hs⟩ := d.steady.passage_support d.dom.isOpen
    d.dom.bounded.isCompact_closure d.dom.nonempty S φ
  let U : Set (ℝ × Plane) := Prod.snd ⁻¹' V
  let f := fun q : ℝ × Plane => adjointTrace d.steady S φ (q.1-(B q.2).1,(B q.2).2)
  have hc : ContDiffOn ℝ ∞ (fun q : ℝ × Plane => B q.2) U :=
    hb.comp contDiffOn_snd (fun _ h => h)
  have hf : ContDiffOn ℝ ∞ f U :=
    ha.comp_contDiffOn ((contDiffOn_fst.sub hc.fst).prodMk hc.snd)
  have hu : Icc 0 S ×ˢ K ⊆ U := fun _ h => (union_subset hΩ hi) (hsub h.2)
  obtain ⟨p,hp,hpc,hpu,he,hz⟩ := smooth_restriction (isCompact_Icc.prod hk)
    (ho.preimage continuous_snd) hu hf
  refine ⟨p,hp,hpc,fun t z h h' => hw z h (hpu h'),?_⟩
  intro t ht r hr
  let x := Transit.entrance d.steady.Φ c.ξ r
  have hfx : f (t,x) = adjointTrace d.steady S φ (t-r.1,r.2) := by
    simp only [f,x,hinv r hr]
  by_cases h : adjointTrace d.steady S φ (t-r.1,r.2) = 0
  · exact (hz (t,x) (hfx.trans h)).trans h.symm
  · exact (he (show (t,x) ∈ Icc 0 S ×ˢ K from ⟨ht,hs t ht.2 r hr h⟩)).trans hfx

end LocalizedBoundary
