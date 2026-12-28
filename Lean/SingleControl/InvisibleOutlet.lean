module
public import SingleControl.InvisibleOdd

/-! # Invisibility of changing only the outlet at first order -/

@[expose] public noncomputable section
namespace SingleControl.Invisible
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace

variable {Ω Γ : Set Plane} {ν T : ℝ}

open EndpointRank Planar.ArcControl Reflection
variable {Γ' : Set Plane} {c : Arcs Ω Γ} {p : Densities c} {d : Arcs Ω Γ'}
  {φ : ℝ → ℝ} {a : ℝ} {S : Mirror}

/-- Exact first-order silence, with differentiability and a unique physical endpoint. -/
def Silent (dom : Domain Ω Γ) (p : Densities c) (φ : ℝ → ℝ) (ν a T : ℝ) : Prop :=
  ∃ P : space a T true → X Ω, P 0 = 0 ∧
    (∀ u y, wallEnd p φ ν a T 0 0 u y ↔ P u = y) ∧
    Differentiable ℝ (observe dom ∘ P) ∧
    fderiv ℝ (observe dom ∘ P) 0 = 0

theorem silent_of_blocks (dom : Domain Ω Γ) (p : Densities c) (hφ : Inlet.Trace c φ)
    (hν : 0 < ν) (ha : 0 < a) (hat : a < T) {Z : Scalar Ω} (hZ : HarmonicExtension c φ Z)
    (m : DirichletModes Ω) (hm : ∀ r, (∫ x in Ω,block m r Z x) = 0) :
    Silent dom p φ ν a T := by
  obtain ⟨W,P,hW,h0,he,hp⟩ := first_variation (E := ℝ) dom p hφ hν ha hat
  obtain ⟨hd,hf,_⟩ := hp m (observe dom)
  rw [unique_extension dom hW hZ] at hf
  refine ⟨P,h0,he,hd,?_⟩
  have hl : images m ((observe dom).comp
      (reconstruction dom.curl_bijective).toContinuousLinearMap) Z ≤ ⊥ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨r,hr,rfl⟩
    change observe dom (reconstruction dom.curl_bijective (block m r Z)) = 0
    rw [observe_apply,observe_block dom m Z hr,hm,mul_zero]
  rw [← hf] at hl
  ext u
  exact hl (LinearMap.mem_range_self _ u)

/-- Only the inlet is shared. The outlet position, its length and both
normal densities may all change. -/
theorem moved_outlet (dom : Domain Ω Γ) (dom' : Domain Ω Γ') (hφ : Inlet.Trace c φ)
    (h : Symmetric S p φ) (q : Densities d)
    (hl : c.L = d.L) (he : EqOn c.ξ d.ξ (Ioo 0 c.L))
    (hν : 0 < ν) (ha : 0 < a) (hat : a < T) :
    Silent dom p φ ν a T ∧ Silent dom' q φ ν a T := by
  have hφ' : Inlet.Trace d φ := ⟨hφ.smooth,fun y hy => hφ.off y (by rwa [hl])⟩
  obtain ⟨Z,_,hZ,_⟩ := modal_law dom p hφ hν ha hat
  obtain ⟨W,_,hW,_⟩ := modal_law dom' q hφ' hν ha hat
  obtain ⟨m⟩ := dirichlet_modes dom.isOpen dom.bounded
  have hm := symmetric_mass dom hφ h hZ m
  rw [← same_harmonic dom hl he hZ hW] at hW
  exact ⟨silent_of_blocks dom p hφ hν ha hat hZ m hm,
    silent_of_blocks dom' q hφ' hν ha hat hW m hm⟩

end SingleControl.Invisible
