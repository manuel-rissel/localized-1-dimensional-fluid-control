module
public import SingleControl.InteriorDomain
public import SingleControl.WallDomain

/-! # One scalar control for either fixed profile

The initial velocity is orthogonal to all H¹ gradients. The same observation
and target occur in the two conclusions. In the local case the values of the
observation outside its domain do not enter the proof.
-/

@[expose] public noncomputable section
namespace SingleControl
open Set MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial Planar.ArcControl
open scoped Topology ContDiff

/-- Bounded-domain main theorem with a prescribed terminal window and both
supplementary bounds on the boundary coefficient. The linear case permits
dependent observations. Both endpoints belong to U. -/
theorem main_theorem {Ω Γ ω₀ : Set Plane} (dom : Domain Ω Γ)
    {c : Arcs Ω Γ} (p : Densities c)
    (hsub : ω₀ ⊆ Ω) {z : Plane} {a : ℝ} (ha : 0 < a)
    (hω : Interior.ClosedDisk z (3*a) ⊆ ω₀)
    {ν T b ε ζ : ℝ} (hν : 0 < ν) (hb : 0 ≤ b) (ht : b < T) (hε : 0 < ε) (hζ : 0 < ζ)
    {x : H Ω} (hx : Interior.Orthogonal Ω x) {F : ℝ → H Ω}
    (hF : MemLp F 2 (volume.restrict (Ioo 0 T))) (v : X Ω)
    {k : ℕ} (hk : 1 ≤ k) (G : X Ω → EuclideanSpace ℝ (Fin k))
    {U : Set (X Ω)} (hU : U ∈ 𝓝 v)
    (hG : (∃ L : X Ω →L[ℝ] EuclideanSpace ℝ (Fin k), EqOn G L U) ∨
      (ContDiffOn ℝ 1 G U ∧ Function.Surjective (fderiv ℝ G v))) :
    (∃ α : ℝ → ℝ, ContDiff ℝ ∞ α ∧ HasCompactSupport α ∧ tsupport α ⊆ Ioo b T ∧
      ∃ y : X Ω, Interior.Solves Ω ν T x (fun t => F t + α t • Interior.field Ω ha z) y ∧
        y ∈ U ∧ ‖y-v‖ < ε ∧ G y = G v) ∧
    (∃ (α : ℝ → ℝ) (u : Wall.Motion p p.u ν T F α) (y : X Ω),
      ContDiff ℝ ∞ α ∧ HasCompactSupport α ∧ tsupport α ⊆ Ioo b T ∧
      (∫ t in (0:ℝ)..T, α t) = 0 ∧
      sSup ((fun t => |∫ s in (0:ℝ)..t, α s|) '' Icc 0 T) < ζ ∧
      u.U 0 = x ∧ u.U T = val Ω y ∧ y ∈ U ∧ ‖y-v‖ < ε ∧ G y = G v) := by
  have d : Interior.SmoothDomain Ω :=
    ⟨dom.isOpen, dom.bounded, dom.nonempty, dom.simplyConnected, dom.smooth⟩
  have hx' := (Interior.orthogonal_iff d x).mp hx
  rcases hG with ⟨L, hL⟩ | ⟨hC, hD⟩
  · obtain ⟨r, hr, hs⟩ := Metric.mem_nhds_iff.mp hU
    have finish (y : X Ω) (he : ‖y-v‖ < min ε r) (h : L y = L v) :
        y ∈ U ∧ ‖y-v‖ < ε ∧ G y = G v := by
      obtain ⟨he', hr'⟩ := lt_min_iff.mp he
      have hy := hs (Metric.mem_ball.mpr (show dist y v < r by rwa [dist_eq_norm]))
      exact ⟨hy, he', (hL hy).trans (h.trans (hL (mem_of_mem_nhds hU)).symm)⟩
    obtain ⟨α, hα, hc, hw, y, hy, he, hl⟩ :=
      Interior.interior_control d hsub ha hω hν (hb.trans_lt ht) (lt_min hε hr) hx hF v L hb ht
    obtain ⟨β, u, w, hβ, hbc, hbw, hz, hs', hi, hf, he', hl'⟩ :=
      Wall.one_boundary_profile dom p hν hb ht (lt_min hε hr) hζ hx' hF hk L v
    exact ⟨⟨α, hα, hc, hw, y, hy, finish y he hl⟩,
      ⟨β, u, w, hβ, hbc, hbw, hz, hs', hi, hf, finish w he' hl'⟩⟩
  · exact ⟨Interior.interior_nonlinear_on d hsub ha hω hν hb ht hε hx hF G v hU hC hD,
      Wall.one_boundary_profile_nonlinear dom p hν hb ht hε hζ hx' hF G v hU hC hD⟩

end SingleControl
