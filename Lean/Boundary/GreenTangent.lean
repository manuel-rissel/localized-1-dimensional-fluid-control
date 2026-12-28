module -- Modified for this formalization under Apache-2.0. See NOTICE.
public import Boundary.GreenPatch
public import Boundary.Piola
public import Boundary.HarmonicPair

/-!
# Zero flux on the complement of the control arc

Differentiating the defining function along the wall shows that the
coordinate tangent and the velocity lie in the kernel of the same
nonzero linear form. The corresponding Piola flux therefore vanishes.
-/

@[expose] public noncomputable section
namespace LocalizedBoundary.Green
open Set Spatial Filter
open scoped Topology ContDiff

variable {Ω Γ : Set Plane} {c : Chart Ω Γ} {s : Switched.Stream} {P : ℝ → ℝ × ℝ}

private theorem kernel_area {x : Plane} {ρ : Plane → ℝ}
    (hn : gradient ρ x ≠ 0) {v w : Plane}
    (hv : fderiv ℝ ρ x v = 0) (hw : fderiv ℝ ρ x w = 0) :
    v.1 * w.2 - v.2 * w.1 = 0 := by
  rw [FlowAnalysis.PhysicalStress.clm_apply_coordinates] at hv hw
  simp only [smul_eq_mul] at hv hw
  by_contra h
  apply hn
  ext i
  fin_cases i
  · simp only [Fin.zero_eta,gradient_zero,PiLp.zero_apply]
    apply mul_right_cancel₀ h
    linear_combination w.2 * hv - v.2 * hw
  · simp only [Fin.reduceFinMk,gradient_one,PiLp.zero_apply]
    apply mul_right_cancel₀ h
    linear_combination v.1 * hw - w.1 * hv

theorem defining_tangent (h : s.Realizes c P)
    (hp : ∀ t ∉ Icc (1:ℝ) 4, P t = 0)
    {x : Plane} (hx : x ∈ frontier Ω) (hout : x ∉ c.ξ '' Icc (1:ℝ) 4)
    (dom : Domain Ω Γ) :
    ∃ ρ : Plane → ℝ, ContDiff ℝ ∞ ρ ∧ gradient ρ x ≠ 0 ∧
      (∀ᶠ z in 𝓝 x, z ∈ Ω ↔ ρ z < 0) ∧
      fderiv ℝ ρ x (Extension.field s.ψ x) = 0 := by
  by_cases hi : x ∈ c.ξ '' Ioo (0:ℝ) 5
  · obtain ⟨t,ht,rfl⟩ := hi
    obtain ⟨ρ,hρ,_,hn,hz,he⟩ := c.normal t ht
    refine ⟨ρ,hρ,hn,hz,?_⟩
    have hf := h.flux t ht
    rw [hp t (fun hm => hout ⟨t,hm,rfl⟩)] at hf
    have hzero : Transit.dot (PotentialData.normal c t)
        (Extension.field s.ψ (c.ξ t)) = 0 := by
      simpa [PotentialData.normal] using hf
    rw [PotentialData.deriv_normal he] at hzero
    exact (mul_eq_zero.mp hzero).resolve_left (inv_ne_zero (norm_ne_zero_iff.mpr hn))
  · obtain ⟨ρ,hρ,_,hn,hz⟩ := dom.smooth x hx
    exact ⟨ρ,hρ,hn,hz,h.outer x hx hi ρ hρ hn hz⟩

theorem Patch.tangent (p : Patch Ω) {X : Plane → Plane}
    (ho : ∀ x ∈ frontier Ω, x ∉ c.ξ '' Icc (1:ℝ) 4 →
      ∃ ρ : Plane → ℝ, ContDiff ℝ ∞ ρ ∧ gradient ρ x ≠ 0 ∧
        (∀ᶠ z in 𝓝 x, z ∈ Ω ↔ ρ z < 0) ∧ fderiv ℝ ρ x (X x) = 0)
    (q : Plane → ℝ) (y : ℝ) (hy : (0,y) ∈ p.V)
    (hout : p.B (0,y) ∉ c.ξ '' Icc (1:ℝ) 4) :
    (piola p.B (fun x => q x • X x) (0,y)).1 = 0 := by
  obtain ⟨ρ,hρ,hn,hz,hv⟩ := ho _ (p.wall _ hy rfl) hout
  have hd := (hasDerivAt_const y (0:ℝ)).prodMk (hasDerivAt_id' y)
  have hb := (p.smoothB.differentiable (by simp) (0,y)).hasFDerivAt.comp_hasDerivAt y hd
  have he : ∀ᶠ t in 𝓝 y, ρ (p.B (0,t)) = 0 := by
    filter_upwards [hd.continuousAt.eventually (p.openV.eventually_mem hy),
      hb.continuousAt.eventually hz.eventually_nhds] with t ht hsign
    exact Chart.defining_zero hρ.continuous (p.wall (0,t) ht rfl) hsign
  have hw := ((hρ.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt y hb).unique
    ((hasDerivAt_const y (0:ℝ)).congr_of_eventuallyEq he)
  apply kernel_area hn _ hw
  rw [map_smul,hv,smul_zero]

end LocalizedBoundary.Green
