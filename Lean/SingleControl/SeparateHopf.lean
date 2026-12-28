module
public import SingleControl.Arclength
public import Boundary.HarmonicHopf
public import Boundary.HarmonicStream
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Tactic.Linarith

/-! # Strict positivity and the normal response of a remote harmonic probe

The conformal Hopf theorem gives strict interior positivity and a nonzero
differential at a boundary minimum. To obtain its sign in the arclength
chart, rule out a common direction of descent for the probe and the local
defining function. This uses only the outward-normal convention of Arcs.
-/
@[expose] public noncomputable section
namespace SingleControl.Separate
open Filter Set LocalizedBoundary LocalizedBoundary.Spatial
open Planar.ArcControl SingleControl.Rigidity
open scoped ContDiff Topology InnerProductSpace

variable {Ω Γ : Set Plane} {g : Switched.Stream} {c : Arcs Ω Γ} {s : ℝ}

theorem probe_pos (dom : Domain Ω Γ) (hg : g.Harmonic Ω)
    (hw : ∀ x ∈ frontier Ω, 0 ≤ g.ψ x) (hp : ∃ x ∈ frontier Ω, 0 < g.ψ x)
    (hz : ∃ x ∈ frontier Ω, g.ψ x = 0) : ∀ x ∈ Ω, 0 < g.ψ x := by
  obtain ⟨x,hx,h₀⟩ := hz
  exact (dom.harmonic_hopf g.smooth hg hw hp hx h₀).2

/-- The product space of coordinates and the Euclidean vector space use
different ambient norms. The physical pairing uses the Euclidean one. -/
theorem gradient_direction (u : Plane → ℝ) (x : Plane) (v : Vec) :
    fderiv ℝ u x (v 0,v 1) = ⟪gradient u x,v⟫_ℝ := by
  have he : (v 0,v 1) = v 0 • ((1,0) : Plane) + v 1 • ((0,1) : Plane) := by
    ext <;> simp
  rw [he,map_add,map_smul,map_smul]
  simp [PiLp.inner_apply,Fin.sum_univ_two]

theorem descent_ray {u : Plane → ℝ} {x : Plane} {v : Vec}
    (hu : ContDiff ℝ ∞ u) (hz : u x = 0) (hv : ⟪gradient u x,v⟫_ℝ < 0) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), u (x + t • (v 0,v 1)) < 0 := by
  have hd : fderiv ℝ u x (v 0,v 1) < 0 := by
    rwa [gradient_direction]
  have hl := (hu.differentiable (by simp) x).hasFDerivAt.hasLineDerivAt (v 0,v 1)
  filter_upwards [hl.tendsto_slope_zero_right.eventually (eventually_lt_nhds hd),
    self_mem_nhdsWithin] with t ht ht'
  simp only [hz,sub_zero,smul_eq_mul] at ht
  exact neg_of_mul_neg_right ht (inv_nonneg.mpr (le_of_lt (show 0 < t from ht')))

/-- At a boundary minimum, a nonzero gradient has strictly negative
pairing with the outward arclength normal. -/
theorem outward_negative {u : Plane → ℝ} (hu : ContDiff ℝ ∞ u)
    (hi : ∀ x ∈ Ω, 0 < u x) (hs : s ∈ Ioo 0 c.L)
    (hz : u (c.ξ s) = 0) (hn : gradient u (c.ξ s) ≠ 0) :
    fderiv ℝ u (c.ξ s) ((inlet c).normal s) < 0 := by
  obtain ⟨ρ,hρ,h₀,hreg,hΩ,hN⟩ := c.normal s (Or.inl (Ioo_subset_Icc_self hs))
  have hunit : ‖c.n s‖ = 1 := by
    rw [hN,norm_smul_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hreg)]
  by_contra! h
  have hdot : 0 ≤ ⟪gradient u (c.ξ s),c.n s⟫_ℝ := by
    rw [← gradient_direction]
    exact h
  let v := -(gradient u (c.ξ s) + c.n s)
  have ha : ⟪gradient u (c.ξ s),v⟫_ℝ < 0 := by
    unfold v
    rw [inner_neg_right,inner_add_right,real_inner_self_eq_norm_sq]
    exact neg_neg_of_pos (add_pos_of_pos_of_nonneg (sq_pos_of_pos (norm_pos_iff.mpr hn)) hdot)
  have hb : ⟪c.n s,v⟫_ℝ < 0 := by
    unfold v
    rw [inner_neg_right,inner_add_right,real_inner_self_eq_norm_sq,hunit,real_inner_comm]
    linarith
  rw [hN,real_inner_smul_left] at hb
  have hc := descent_ray hρ h₀ (neg_of_mul_neg_right hb (inv_nonneg.mpr (norm_nonneg _)))
  have hlim : Tendsto (fun t : ℝ => c.ξ s + t • (v 0,v 1)) (𝓝[>] 0) (𝓝 (c.ξ s)) := by
    have hf : Continuous (fun t : ℝ => c.ξ s + t • (v 0,v 1)) := by fun_prop
    simpa only [zero_smul,add_zero] using
      (hf.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto
  obtain ⟨t,ht,hneg,hmem⟩ :=
    ((hlim.eventually hΩ).and ((descent_ray hu hz ha).and hc)).exists
  exact hneg.not_ge (hi _ (ht.mpr hmem)).le

theorem probe_inward_pos (dom : Domain Ω Γ) (hg : g.Harmonic Ω)
    (hw : ∀ x ∈ frontier Ω, 0 ≤ g.ψ x) (hp : ∃ x ∈ frontier Ω, 0 < g.ψ x)
    (hs : s ∈ Ioo 0 c.L) (hz : g.ψ (c.ξ s) = 0) :
    0 < fderiv ℝ g.ψ (c.ξ s) (-(inlet c).normal s) := by
  obtain ⟨U,_,hΓ⟩ := dom.arc
  have hsub : Γ ⊆ frontier Ω := by rw [hΓ]; exact inter_subset_right
  have hx := hsub (c.wall (Or.inl (Ioo_subset_Icc_self hs)))
  obtain ⟨hn,hi⟩ := dom.harmonic_hopf g.smooth hg hw hp hx hz
  rw [map_neg,neg_pos]
  exact outward_negative g.smooth hi hs hz hn

theorem probe_hopf (dom : Domain Ω Γ) (hg : g.Harmonic Ω)
    (hw : ∀ x ∈ frontier Ω, 0 ≤ g.ψ x) (hp : ∃ x ∈ frontier Ω, 0 < g.ψ x)
    (hs : s ∈ Ioo 0 c.L) (hz : g.ψ (c.ξ s) = 0) :
    fderiv ℝ g.ψ (c.ξ s) ((inlet c).normal s) ≠ 0 := by
  have h := probe_inward_pos dom hg hw hp hs hz
  rw [map_neg,neg_pos] at h
  exact h.ne

end SingleControl.Separate
