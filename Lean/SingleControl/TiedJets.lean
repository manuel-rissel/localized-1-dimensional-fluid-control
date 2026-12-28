module
public import SingleControl.TiedCauchy
public import Mathlib.Analysis.Calculus.Deriv.Shift

/-! # Signed arclength changes in the harmonic bracket identity -/

@[expose] public noncomputable section
namespace SingleControl.Tied
open Set Filter LocalizedBoundary LocalizedBoundary.Spatial
open Planar.ArcControl SingleControl.Rigidity SingleControl.Separate
open scoped ContDiff Topology

variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p : Densities c} {dom : Domain Ω Γ}

variable {a b d e s : ℝ} {u v : Switched.Stream}

theorem orientation_sq (he : e = 1 ∨ e = -1) : e * e = 1 := by
  rcases he with rfl|rfl <;> simp

theorem signed_deriv {f : ℝ → ℝ} (he : e = 1 ∨ e = -1)
    (h : ∀ᶠ t in 𝓝 s, f (e*t+d) = e * f t) :
    deriv f (e*s+d) = deriv f s := by
  have hy : (fun t => f (e*t+d)) =ᶠ[𝓝 s] fun t => e * f t := h
  have h₁ := deriv_comp_mul_left e (fun t => f (t+d)) s
  rw [smul_eq_mul,deriv_comp_add_const] at h₁
  apply mul_left_cancel₀ (left_ne_zero_of_mul ((orientation_sq he).trans_ne one_ne_zero))
  exact h₁.symm.trans (hy.deriv_eq.trans (deriv_const_mul_field e))

theorem unsigned_deriv {f : ℝ → ℝ} (he : e = 1 ∨ e = -1)
    (h : ∀ᶠ t in 𝓝 s, f (e*t+d) = f t) :
    deriv f (e*s+d) = e * deriv f s := by
  have hy : (fun t => f (e*t+d)) =ᶠ[𝓝 s] f := h
  have h₁ := deriv_comp_mul_left e (fun t => f (t+d)) s
  rw [smul_eq_mul,deriv_comp_add_const] at h₁
  rw [← (h₁.symm.trans hy.deriv_eq),← mul_assoc,orientation_sq he,one_mul]

theorem jets (he : e = 1 ∨ e = -1) (hs : s ∈ Ioo a b)
    (h : ∀ t ∈ Ioo a b, u.ψ (c.ξ (e*t+d)) = e * u.ψ (c.ξ t))
    (hn : ∀ t ∈ Ioo a b, wallD c u.ψ (e*t+d) = e * wallD c u.ψ t) :
    Jet.Matches e ((pullCollar (inlet c) u.ψ).jet s)
      ((pullCollar (inlet c) u.ψ).jet (e*s+d)) := by
  have h₁ (t : ℝ) (ht : t ∈ Ioo a b) :
      deriv (u.ψ ∘ c.ξ) (e*t+d) = deriv (u.ψ ∘ c.ξ) t :=
    signed_deriv he ((isOpen_Ioo.eventually_mem ht).mono h)
  have hw : (pullCollar (inlet c) u.ψ).wall = wallD c u.ψ :=
    funext fun _ => pullCollar_wall _ u.smooth _
  simp only [Jet.Matches,Collar.jet,pullCollar_trace,hw]
  exact ⟨h₁ _ hs,hn _ hs,unsigned_deriv he ((isOpen_Ioo.eventually_mem hs).mono h₁),
    signed_deriv he ((isOpen_Ioo.eventually_mem hs).mono hn)⟩

theorem curvature_at (dom : Domain Ω Γ) (he : e = 1 ∨ e = -1) (hs : s ∈ Ioo a b)
    (hi : s ∈ Ioo 0 c.L) (hj : e*s+d ∈ Ioo 0 c.L) (hu : u.Harmonic Ω) (hv : v.Harmonic Ω)
    (fu : ∀ t ∈ Ioo a b, u.ψ (c.ξ (e*t+d)) = e * u.ψ (c.ξ t))
    (fv : ∀ t ∈ Ioo a b, v.ψ (c.ξ (e*t+d)) = e * v.ψ (c.ξ t))
    (nu : ∀ t ∈ Ioo a b, wallD c u.ψ (e*t+d) = e * wallD c u.ψ t)
    (nv : ∀ t ∈ Ioo a b, wallD c v.ψ (e*t+d) = e * wallD c v.ψ t)
    (du : deriv (u.ψ ∘ c.ξ) s = 1) (dv : deriv (v.ψ ∘ c.ξ) s = 0)
    (hv' : wallD c v.ψ s ≠ 0)
    (hb : wallD c (physicalPoisson u.ψ v.ψ) (e*s+d) = e * wallD c (physicalPoisson u.ψ v.ψ) s) :
    curvature (inlet c) (e*s+d) = curvature (inlet c) s := by
  symm
  apply Jet.curvature_of_bump (by rw [sq,orientation_sq he])
    (jets he hs fu nu) (jets he hs fv nv)
  · simp only [Collar.jet,pullCollar_trace]
    exact du
  · simp only [Collar.jet,pullCollar_trace]
    exact dv
  · simp only [Collar.jet,pullCollar_wall _ v.smooth]
    exact hv'
  rw [← collar_jet_identity dom hi u.smooth v.smooth (harmonic_eq hu) (harmonic_eq hv),
    ← collar_jet_identity dom hj u.smooth v.smooth (harmonic_eq hu) (harmonic_eq hv),
    hb,← mul_assoc,orientation_sq he,one_mul]

end SingleControl.Tied
