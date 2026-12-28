module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.LinearizedVorticity
public import FlowAnalysis.RealPoissonUniqueness
public import FlowAnalysis.PhysicalMean

@[expose] public section

/-!
# Physical Hodge uniqueness with the velocity mean retained

An actual smooth periodic field with zero divergence and zero curl has
harmonic components.  The already constructed and Fourier-verified periodic
Poisson solver gives uniqueness at fixed mean, so a field whose mean is
also zero vanishes pointwise.  The velocity mean is an essential condition:
curl and divergence alone do not detect a constant vector field.
-/

noncomputable section

namespace FlowAnalysis.PhysicalVorticityUniqueness

open Set MeasureTheory Periodization PhysicalStress PeriodicStationarity
open GlobalVectorCalculus ViscousProfiles RealPeriodicPoisson RealPoissonUniqueness
open PhysicalMean

abbrev Plane := ℝ × ℝ

theorem scalar_eq_zero_of_laplacian_mean_zero (f : Plane → ℝ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hp : ∀ p n, f (p + shift 1 n) = f p)
    (hm : realMean f hf hp = 0) (hl : ∀ p, scalarNegativeLaplacian f p = 0) :
    f = fun _ => 0 := by
  apply eq_of_mean_zero_negativeLaplacian f (fun _ => 0) hf contDiff_const hp
    (fun _ _ => rfl) hm
  · rw [realMean_eq_cell _ contDiff_const (fun _ _ => rfl) 0 0]
    simp
  · funext p
    rw [hl]
    simp [scalarNegativeLaplacian, Concentration.directionalWord]

/-- Both first-order constraints make the actual component Laplacians vanish. -/
theorem negativeLaplacian_zero_of_divergence_curl_zero (u : Plane → Plane)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (hd : ∀ p, divergence u p = 0) (hc : ∀ p, planarCurl u p = 0) (p : Plane) :
    negativeLaplacian u p = 0 := by
  have hD : divergence u = fun _ => 0 := funext hd
  have hC : planarCurl u = fun _ => 0 := funext hc
  have h := negativeLaplacian_add_gradient_divergence hu p
  rw [hD, hC] at h
  simpa [planarGradient, quarterTurn] using h

/-- Actual physical curl, divergence and mean determine the zero field. -/
theorem eq_zero_of_divergence_curl_mean_zero (u : Plane → Plane)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (hp : ∀ p n, u (p + shift 1 n) = u p)
    (hd : ∀ p, divergence u p = 0) (hc : ∀ p, planarCurl u p = 0)
    (hm : physicalMean u = 0) : u = fun _ => 0 := by
  have hl := negativeLaplacian_zero_of_divergence_curl_zero u hu hd hc
  have hp₁ : ∀ p n, (u (p + shift 1 n)).1 = (u p).1 :=
    fun p n => congrArg Prod.fst (hp p n)
  have hp₂ : ∀ p n, (u (p + shift 1 n)).2 = (u p).2 :=
    fun p n => congrArg Prod.snd (hp p n)
  have hm₁ : realMean (fun p => (u p).1) hu.fst hp₁ = 0 := by
    rw [realMean_eq_cell _ hu.fst hp₁ 0 0]
    simp only [zero_add]
    change (∫ p in cell 1, (u p).1) = 0
    rw [← physicalMean_fst u hu.continuous, hm]
    rfl
  have hm₂ : realMean (fun p => (u p).2) hu.snd hp₂ = 0 := by
    rw [realMean_eq_cell _ hu.snd hp₂ 0 0]
    simp only [zero_add]
    change (∫ p in cell 1, (u p).2) = 0
    rw [← physicalMean_snd u hu.continuous, hm]
    rfl
  have he₁ := scalar_eq_zero_of_laplacian_mean_zero (fun p => (u p).1) hu.fst hp₁ hm₁
    (fun p => congrArg Prod.fst (hl p))
  have he₂ := scalar_eq_zero_of_laplacian_mean_zero (fun p => (u p).2) hu.snd hp₂ hm₂
    (fun p => congrArg Prod.snd (hl p))
  funext p
  exact Prod.ext (congrFun he₁ p) (congrFun he₂ p)

end FlowAnalysis.PhysicalVorticityUniqueness
