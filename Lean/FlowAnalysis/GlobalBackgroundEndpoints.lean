module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.FiniteProfileBackground

@[expose] public section

/-!
# Vanishing background forces on idle time neighborhoods

Vanishing of the actual Sobolev realization implies pointwise vanishing
of a smooth periodic physical field, by genuine Fourier uniqueness.
Thus a Helmholtz background is zero whenever all its finite profile
coefficients are zero. If those coefficients vanish on time neighborhoods,
their actual time derivatives vanish as well. Both the Euler force and
the viscous field consequently vanish there, including the
initial and terminal idle intervals.
-/

noncomputable section

namespace FlowAnalysis.GlobalBackgroundEndpoints

open Set Filter
open scoped Topology
open PhysicalStress Periodization PeriodicStationarity ViscousProfiles GlobalVectorCalculus
open GlobalBackgroundForces GlobalBackgroundEvolution FiniteProfileBackground
open TorusFourier FourierLeray TorusSobolev TorusSmooth SmoothSobolev SobolevLens
open TorusLaplacian CoreTransportSobolev LocalTorusForcing

abbrev Plane := ℝ × ℝ

/-- The actual smooth physical field is determined by its canonical
Sobolev realization; equality is not merely almost everywhere here. -/
theorem physical_eq_zero_of_planarSobolev_eq_zero (m : ℕ) (u : Plane → Plane)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hp : ∀ p n, u (p + shift 1 n) = u p)
    (hz : planarSobolev m u hu hp = 0) : u = fun _ => 0 := by
  have hL2 : vectorL2 (ofPeriodicPlanar u hu hp) = 0 :=
    congrArg (fun v : Sobolev (m : ℝ) => v.1) hz
  have hscalar (i : Fin 2) : (ofPeriodicPlanar u hu hp i).val = 0 := by
    apply continuous_eq_zero_of_fourier_zero
    intro k
    rw [← vectorL2_fourier_component, hL2, map_zero]
    rfl
  funext p
  apply Prod.ext
  · have h := congrArg (fun f : C(Torus, ℂ) => f (toTorus p)) (hscalar 0)
    change ((u p).1 : ℂ) = 0 at h
    exact_mod_cast h
  · have h := congrArg (fun f : C(Torus, ℂ) => f (toTorus p)) (hscalar 1)
    change ((u p).2 : ℂ) = 0 at h
    exact_mod_cast h

variable {ι : Type*} [Fintype ι]

theorem combination_eq_zero_of_coefficients_zero (c : ι → ℝ) (h : ι → Plane → Plane)
    (hc : ∀ i, c i = 0) : combination c h = fun _ => 0 := by
  funext p
  simp only [combination, hc, zero_smul, Finset.sum_const_zero]

/-- A solenoidal gradient decomposition gives the actual P H, so zero
finite coefficients force the complete physical velocity to be zero. -/
theorem velocity_eq_zero_of_coefficients_zero (m : ℕ)
    (c : ι → ℝ) (h : ι → Plane → Plane) (U : Plane → Plane) (γ : Plane → ℝ)
    (hh : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (h i))
    (hp : ∀ i p n, h i (p + shift 1 n) = h i p)
    (hU : ContDiff ℝ (⊤ : ℕ∞) U) (hγ : ContDiff ℝ (⊤ : ℕ∞) γ)
    (hUp : ∀ p n, U (p + shift 1 n) = U p)
    (hγp : ∀ p n, γ (p + shift 1 n) = γ p)
    (hdiv : ∀ p, divergence U p = 0)
    (hdecomp : U = fun p => combination c h p + planarGradient γ p)
    (hc : ∀ i, c i = 0) : U = fun _ => 0 := by
  apply physical_eq_zero_of_planarSobolev_eq_zero m U hU hUp
  have heq := projection_eq_of_gradient_decomposition m U (combination c h) γ hU
    (combination_contDiff c h hh) hγ hUp (combination_periodic c h hp) hγp hdiv hdecomp
  rw [planarSobolev_combination m c h hh hp] at heq
  simp only [hc, zero_smul, Finset.sum_const_zero, map_zero] at heq
  exact heq.symm

/-- Actual time-local coefficient vanishing gives simultaneous vanishing
of the physical velocity, Euler force, and negative Laplacian. -/
theorem background_and_forces_eq_zero_of_locally_zero_coefficients (m : ℕ)
    (b : ι → ℝ → ℝ) (h : ι → Plane → Plane) (U : ℝ → Plane → Plane) (γ : ℝ → Plane → ℝ)
    (hb : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (b i))
    (hh : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (h i))
    (hp : ∀ i p n, h i (p + shift 1 n) = h i p)
    (hU : ∀ t, ContDiff ℝ (⊤ : ℕ∞) (U t))
    (hγ : ∀ t, ContDiff ℝ (⊤ : ℕ∞) (γ t))
    (hUp : ∀ t p n, U t (p + shift 1 n) = U t p)
    (hγp : ∀ t p n, γ t (p + shift 1 n) = γ t p)
    (hdiv : ∀ t p, divergence (U t) p = 0)
    (hdecomp : ∀ t, U t = fun p => background b h t p + planarGradient (γ t) p)
    (t : ℝ) (hzero : ∀ i, b i =ᶠ[𝓝 t] fun _ => 0) :
    U t = (fun _ => 0) ∧ backgroundForce (background b h) U t = (fun _ => 0) ∧
      negativeLaplacian (U t) = (fun _ => 0) := by
  have hc : ∀ i, b i t = 0 := fun i => (hzero i).eq_of_nhds
  have hdc : ∀ i, deriv (b i) t = 0 := by
    intro i
    simpa only [deriv_const] using (hzero i).deriv_eq
  have hvel := velocity_eq_zero_of_coefficients_zero m (fun i => b i t) h (U t) (γ t)
    hh hp (hU t) (hγ t) (hUp t) (hγp t) (hdiv t) (hdecomp t) hc
  have htime : timeDerivative (background b h) t = fun _ => 0 := by
    rw [timeDerivative_background b h hb hh t]
    exact combination_eq_zero_of_coefficients_zero _ h hdc
  refine ⟨hvel, ?_, ?_⟩
  · funext p
    simp [backgroundForce, eulerForce, vorticityForce, quarterTurn, htime, hvel]
  · rw [hvel]
    funext p
    simp [negativeLaplacian, scalarNegativeLaplacian, Concentration.directionalWord,
      fderiv_const_apply]

end FlowAnalysis.GlobalBackgroundEndpoints
