module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.GlobalBackgroundEvolution

@[expose] public section

/-!
# The finite-profile background has genuine Sobolev derivatives

For H(t,p)=sum_i b_i(t) h_i(p), every spatial and temporal identification
is proved from the actual finite sum. In particular, the Sobolev-valued
time derivative required by the global Euler-force theorem is a result,
not an additional regularity assumption. The common support and zero
mean likewise follow from the fixed physical profiles.
-/

noncomputable section

namespace FlowAnalysis.FiniteProfileBackground

open Set PhysicalStress Periodization PeriodicStationarity ViscousProfiles
open GlobalVectorCalculus GlobalBackgroundForces GlobalBackgroundEvolution
open TorusFourier FourierLeray TorusSobolev TorusSmooth SmoothSobolev SobolevLens
open CoreTransportSobolev PhysicalQuadratic ActuatorMean LocalTorusForcing

abbrev Plane := ℝ × ℝ

variable {ι : Type*} [Fintype ι]

def combination (c : ι → ℝ) (h : ι → Plane → Plane) (p : Plane) : Plane :=
  ∑ i, c i • h i p

def background (b : ι → ℝ → ℝ) (h : ι → Plane → Plane) (t : ℝ) : Plane → Plane :=
  combination (fun i => b i t) h

theorem combination_contDiff (c : ι → ℝ) (h : ι → Plane → Plane)
    (hh : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (h i)) :
    ContDiff ℝ (⊤ : ℕ∞) (combination c h) :=
  ContDiff.sum (fun i _ => contDiff_const.fun_smul (hh i))

theorem combination_periodic (c : ι → ℝ) (h : ι → Plane → Plane)
    (hp : ∀ i p n, h i (p + shift 1 n) = h i p) (p : Plane) (n : Lattice) :
    combination c h (p + shift 1 n) = combination c h p := by
  unfold combination
  apply Finset.sum_congr rfl
  intro i _
  rw [hp]

theorem background_contDiff (b : ι → ℝ → ℝ) (h : ι → Plane → Plane)
    (hb : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (b i))
    (hh : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (h i)) :
    ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry (background b h)) :=
  ContDiff.sum (fun i _ => ((hb i).comp contDiff_fst).smul ((hh i).comp contDiff_snd))

theorem background_periodic (b : ι → ℝ → ℝ) (h : ι → Plane → Plane)
    (hp : ∀ i p n, h i (p + shift 1 n) = h i p) (t : ℝ) (p : Plane) (n : Lattice) :
    background b h t (p + shift 1 n) = background b h t p :=
  combination_periodic _ h hp p n

theorem coefficient_sum_apply (z : ι → Coefficient) (j : Fin 2) :
    (∑ i, z i) j = ∑ i, z i j :=
  map_sum (PiLp.projₗ (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℂ) j) z Finset.univ

/-- Canonical Sobolev realization preserves this actual finite physical
sum; this is proved through the actual continuous-to-L² linear map. -/
theorem planarSobolev_combination (m : ℕ) (c : ι → ℝ) (h : ι → Plane → Plane)
    (hh : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (h i))
    (hp : ∀ i p n, h i (p + shift 1 n) = h i p) :
    planarSobolev m (combination c h) (combination_contDiff c h hh)
      (combination_periodic c h hp) = ∑ i, c i • planarSobolev m (h i) (hh i) (hp i) := by
  apply Subtype.ext
  change ((inclusion (m : ℝ) (Nat.cast_nonneg m)).restrictScalars ℝ)
      (planarSobolev m (combination c h) (combination_contDiff c h hh)
        (combination_periodic c h hp)) =
    ((inclusion (m : ℝ) (Nat.cast_nonneg m)).restrictScalars ℝ)
      (∑ i, c i • planarSobolev m (h i) (hh i) (hp i))
  rw [map_sum]
  simp_rw [map_smul]
  change ofContinuousLinearMap (vectorContinuous (ofPeriodicPlanar (combination c h)
    (combination_contDiff c h hh) (combination_periodic c h hp))) =
    ∑ i, c i • ofContinuousLinearMap (vectorContinuous (ofPeriodicPlanar (h i) (hh i) (hp i)))
  have hmap : ofContinuousLinearMap
      (∑ i, c i • vectorContinuous (ofPeriodicPlanar (h i) (hh i) (hp i))) =
      ∑ i, c i • ofContinuousLinearMap (vectorContinuous (ofPeriodicPlanar (h i) (hh i) (hp i))) := by
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    exact map_smul ofContinuousLinearMap _ _
  rw [← hmap]
  congr 1
  ext q j
  obtain ⟨p, rfl⟩ := toTorus_surjective q
  fin_cases j
  · change (((∑ i, c i • h i p).1 : ℝ) : ℂ) =
      (∑ i, c i • vectorContinuous (ofPeriodicPlanar (h i) (hh i) (hp i))) (toTorus p) 0
    simp [Prod.fst_sum, Prod.smul_fst, Complex.ofReal_sum, coefficient_sum_apply, Complex.real_smul,
      vectorContinuous_apply]
    rfl
  · change (((∑ i, c i • h i p).2 : ℝ) : ℂ) =
      (∑ i, c i • vectorContinuous (ofPeriodicPlanar (h i) (hh i) (hp i))) (toTorus p) 1
    simp [Prod.snd_sum, Prod.smul_snd, Complex.ofReal_sum, coefficient_sum_apply, Complex.real_smul,
      vectorContinuous_apply]
    rfl

theorem timeDerivative_background (b : ι → ℝ → ℝ) (h : ι → Plane → Plane)
    (hb : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (b i))
    (hh : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (h i)) (t : ℝ) :
    timeDerivative (background b h) t = combination (fun i => deriv (b i) t) h := by
  funext p
  have hd : HasDerivAt (fun s => background b h s p)
      (combination (fun i => deriv (b i) t) h p) t :=
    HasDerivAt.fun_sum (fun i _ =>
      ((hb i).differentiable (by simp) t).hasDerivAt.smul_const (h i p))
  exact (hasDerivAt_timeDerivative (background b h) (background_contDiff b h hb hh) t p).unique hd

/-- The actual finite background curve has the exact Sobolev derivative
given by its already defined physical time derivative, at every order. -/
theorem hasDerivAt_background_sobolev (m : ℕ) (b : ι → ℝ → ℝ) (h : ι → Plane → Plane)
    (hb : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (b i))
    (hh : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (h i))
    (hp : ∀ i p n, h i (p + shift 1 n) = h i p) (t : ℝ) :
    HasDerivAt (fun s => planarSobolev m (background b h s)
      (slice_contDiff _ (background_contDiff b h hb hh) s) (background_periodic b h hp s))
      (planarSobolev m (timeDerivative (background b h) t)
        (timeDerivative_contDiff _ (background_contDiff b h hb hh) t)
        (timeDerivative_periodic _ (background_contDiff b h hb hh) (background_periodic b h hp) t)) t := by
  have hcurve : (fun s => planarSobolev m (background b h s)
      (slice_contDiff _ (background_contDiff b h hb hh) s) (background_periodic b h hp s)) =
      fun s => ∑ i, b i s • planarSobolev m (h i) (hh i) (hp i) := by
    funext s
    exact planarSobolev_combination m (fun i => b i s) h hh hp
  have hderiv : planarSobolev m (timeDerivative (background b h) t)
      (timeDerivative_contDiff _ (background_contDiff b h hb hh) t)
      (timeDerivative_periodic _ (background_contDiff b h hb hh) (background_periodic b h hp) t) =
      ∑ i, deriv (b i) t • planarSobolev m (h i) (hh i) (hp i) := by
    calc
      _ = planarSobolev m (combination (fun i => deriv (b i) t) h)
        (combination_contDiff _ h hh) (combination_periodic _ h hp) :=
          planarSobolev_congr m _ _ _ _ _ _ (timeDerivative_background b h hb hh t)
      _ = _ := planarSobolev_combination m _ h hh hp
  rw [hcurve, hderiv]
  exact HasDerivAt.fun_sum (fun i _ =>
    ((hb i).differentiable (by simp) t).hasDerivAt.smul_const (planarSobolev m (h i) (hh i) (hp i)))

theorem combination_tsupport_subset (c : ι → ℝ) (h : ι → Plane → Plane)
    (K : Set Plane) (hK : IsClosed K) (hs : ∀ i, tsupport (h i) ⊆ K) :
    tsupport (combination c h) ⊆ K := by
  apply closure_minimal _ hK
  intro p hp
  by_contra hn
  apply hp
  apply Finset.sum_eq_zero
  intro i _
  rw [image_eq_zero_of_notMem_tsupport (fun hmem => hn (hs i hmem)), smul_zero]

theorem combination_mean_zero (m : ℕ) (c : ι → ℝ) (h : ι → Plane → Plane)
    (hh : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (h i))
    (hp : ∀ i p n, h i (p + shift 1 n) = h i p)
    (hmean : ∀ i, mean (planarSobolev m (h i) (hh i) (hp i)).1 = 0) :
    mean (planarSobolev m (combination c h) (combination_contDiff c h hh)
      (combination_periodic c h hp)).1 = 0 := by
  rw [planarSobolev_combination m c h hh hp]
  change meanLinear (m : ℝ) (∑ i, c i • planarSobolev m (h i) (hh i) (hp i)) = 0
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [map_smul, meanLinear_apply, hmean, smul_zero]

/-- Both the background's actual time derivative and its curl force
are supported in the common closed quotient support of the profiles. -/
theorem finite_background_force_tsupport_subset
    (b : ι → ℝ → ℝ) (h : ι → Plane → Plane) (U : ℝ → Plane → Plane) (γ : ℝ → Plane → ℝ)
    (hb : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (b i))
    (hh : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (h i))
    (hp : ∀ i p n, h i (p + shift 1 n) = h i p)
    (hU : ∀ t, ContDiff ℝ (⊤ : ℕ∞) (U t))
    (hγ : ∀ t, ContDiff ℝ (⊤ : ℕ∞) (γ t))
    (hUp : ∀ t p n, U t (p + shift 1 n) = U t p)
    (hdecomp : ∀ t, U t = fun p => background b h t p + planarGradient (γ t) p)
    (K : Set Torus) (hK : IsClosed K) (hs : ∀ i, tsupport (h i) ⊆ toTorus ⁻¹' K) (t : ℝ) :
    tsupport (vectorContinuous (ofPeriodicPlanar (backgroundForce (background b h) U t)
      (backgroundForce_contDiff _ _ (background_contDiff b h hb hh) hU t)
      (backgroundForce_periodic _ _ (background_contDiff b h hb hh) (background_periodic b h hp) hUp t))) ⊆ K :=
  backgroundForce_quotient_tsupport_subset _ _ γ (background_contDiff b h hb hh) hU hγ
    (background_periodic b h hp) hUp hdecomp K hK
    (fun s => combination_tsupport_subset (fun i => b i s) h _
      (hK.preimage toTorus_continuous) hs) t

/-- The finite-profile background force has zero actual
mean without a supplied temporal regularity or derivative-mean premise. -/
theorem finite_background_force_mean_zero (m : ℕ)
    (b : ι → ℝ → ℝ) (h : ι → Plane → Plane) (U : ℝ → Plane → Plane)
    (hb : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (b i))
    (hh : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (h i))
    (hp : ∀ i p n, h i (p + shift 1 n) = h i p)
    (hU : ∀ t, ContDiff ℝ (⊤ : ℕ∞) (U t))
    (hUp : ∀ t p n, U t (p + shift 1 n) = U t p)
    (hdiv : ∀ t p, divergence (U t) p = 0)
    (hmean : ∀ i, mean (planarSobolev m (h i) (hh i) (hp i)).1 = 0) (t : ℝ) :
    mean (planarSobolev m (backgroundForce (background b h) U t)
      (backgroundForce_contDiff _ _ (background_contDiff b h hb hh) hU t)
      (backgroundForce_periodic _ _ (background_contDiff b h hb hh) (background_periodic b h hp) hUp t)).1 = 0 :=
  backgroundForce_mean_zero m _ _ (background_contDiff b h hb hh) hU
    (background_periodic b h hp) hUp hdiv t (hasDerivAt_background_sobolev m b h hb hh hp t)
    (fun s => combination_mean_zero m (fun i => b i s) h hh hp hmean)

/-- The projected Euler equation for the actual finite-profile
background; its time regularity is proved from the smooth coefficients. -/
theorem finite_background_projected_euler (m : ℕ)
    (b : ι → ℝ → ℝ) (h : ι → Plane → Plane) (U : ℝ → Plane → Plane) (γ : ℝ → Plane → ℝ)
    (hb : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (b i))
    (hh : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (h i))
    (hp : ∀ i p n, h i (p + shift 1 n) = h i p)
    (hU : ∀ t, ContDiff ℝ (⊤ : ℕ∞) (U t))
    (hγ : ∀ t, ContDiff ℝ (⊤ : ℕ∞) (γ t))
    (hUp : ∀ t p n, U t (p + shift 1 n) = U t p)
    (hγp : ∀ t p n, γ t (p + shift 1 n) = γ t p)
    (hdiv : ∀ t p, divergence (U t) p = 0)
    (hdecomp : ∀ t, U t = fun p => background b h t p + planarGradient (γ t) p) (t : ℝ) :
    HasDerivAt (fun s => planarSobolev m (U s) (hU s) (hUp s))
      (projection (m : ℝ) (planarSobolev m (backgroundForce (background b h) U t)
        (backgroundForce_contDiff _ _ (background_contDiff b h hb hh) hU t)
        (backgroundForce_periodic _ _ (background_contDiff b h hb hh) (background_periodic b h hp) hUp t)) -
        selfConvection m (U t) (hU t) (hUp t)) t :=
  backgroundForce_hasDerivAt_projected_euler m _ _ γ (background_contDiff b h hb hh) hU hγ
    (background_periodic b h hp) hUp hγp hdiv hdecomp t
    (hasDerivAt_background_sobolev m b h hb hh hp t)

end FlowAnalysis.FiniteProfileBackground
