module

public import Planar.InteriorProof.TransportTests

/-!
# Integral conservation in moving coordinates

The moving vorticity has a strong derivative on the entire scalar space.
Its integral is constant when the bounded correction has integral zero.
-/

@[expose] public noncomputable section
namespace Planar.Interior.Transport
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology ContDiff InnerProductSpace

variable {Ω Γ : Set Plane} {ψ : Plane → ℝ}

theorem Pull.integral (p : Pull Ω ψ) (t : ℝ) (f : Scalar Ω) :
    (∫ x in Ω, p.P t f x) = ∫ x in Ω, f x := by
  let e : Plane ≃ₜ Plane :=
    ⟨⟨p.g.Φ t,p.g.Φ (-t),p.inverse t,fun x => by
        rw [← p.g.group,add_neg_cancel,p.g.identity]⟩,
      (p.space_smooth t).continuous,(p.space_smooth (-t)).continuous⟩
  exact (integral_congr_ae (p.formula t f)).trans
    ((p.measure t).integral_comp e.measurableEmbedding (⇑f))

theorem integral_evolution (dom : Domain Ω Γ) (p : Pull Ω ψ) (C : Scalar Ω →L[ℝ] Scalar Ω)
    (hC : ∀ f, (∫ x in Ω, C f x) = 0)
    (U : ℝ → Scalar Ω →L[ℝ] Scalar Ω) (h0 : ∀ f, U 0 f = f)
    (hd : ∀ f t, HasDerivAt (fun r => p.P (-r) (U r f)) (p.P (-t) (C (U t f))) t)
    (f : Scalar Ω) (t : ℝ) : (∫ x in Ω, U t f x) = ∫ x in Ω, f x := by
  let q : Four := ⟨1,0,0,0⟩
  let L := innerSL ℝ (q.scalar dom)
  have he (v : Scalar Ω) : L v = ∫ x in Ω, v x := by
    change ⟪q.scalar dom,v⟫_ℝ = _
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [q.coe_scalar dom] with x hx
    simp [hx,q,Four.eval]
  let g := fun s : ℝ => L (p.P (-s) (U s f))
  have h (s : ℝ) : HasDerivAt g 0 s := by
    have h' := L.hasFDerivAt.comp_hasDerivAt s (hd f s)
    rw [he,p.integral,hC] at h'
    exact h'
  have h' := is_const_of_deriv_eq_zero (fun s => (h s).differentiableAt)
    (fun s => (h s).deriv) t 0
  simpa only [g,he,p.integral,h0] using h'

end Planar.Interior.Transport
