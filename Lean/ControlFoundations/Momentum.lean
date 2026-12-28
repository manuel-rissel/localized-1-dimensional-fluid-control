module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.PeriodicData
public import Mathlib.Analysis.InnerProductSpace.LinearMap

/-!
# Constant tests in the physical momentum equation

Testing the weak velocity equation with a constant field eliminates both
the viscous and convective terms. The resulting balance is derived directly
from the integrated equation in the independent statement of the theorem.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.Momentum

open ControlFoundations.Registry Set MeasureTheory
open scoped ComplexConjugate

def constantField (v : Plane) : C(Torus, Plane) := ⟨fun _ => v, continuous_const⟩

@[simp] theorem constantField_apply (v : Plane) (q : Torus) : constantField v q = v := rfl
@[simp] theorem lift_constantField (v : Plane) : lift (constantField v) = fun _ => v := rfl

theorem constantField_smooth (v : Plane) : IsSmooth (constantField v) := contDiff_const

theorem toL2_component_ae (v : C(Torus, Plane)) (i : Fin 2) :
    (fun q => toL2 v i q) =ᵐ[haar] (fun q => (component (v q) i : ℂ)) :=
  (⟨fun q => (component (v q) i : ℂ), by
    fin_cases i
    · exact Complex.continuous_ofReal.comp v.continuous.fst
    · exact Complex.continuous_ofReal.comp v.continuous.snd⟩ :
      C(Torus, ℂ)).coeFn_toAEEqFun haar

theorem inner_toL2 (v : C(Torus, Plane)) (u : L2) :
    inner ℂ (toL2 v) u =
      ∑ i : Fin 2, ∫ q, inner ℂ (component (v q) i : ℂ) (u i q) ∂haar := by
  rw [PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [toL2_component_ae v i] with q hq
  rw [hq]

/-- A constant coordinate test measures the corresponding spatial mean. -/
theorem pairing_coordinate (u : L2) (i : Fin 2) :
    pairing u (toL2 (constantField (direction i))) = (mean u i).re := by
  have hs := inner_re_symm (𝕜 := ℂ) u (toL2 (constantField (direction i)))
  change (inner ℂ u (toL2 (constantField (direction i)))).re =
    (inner ℂ (toL2 (constantField (direction i))) u).re at hs
  rw [pairing, hs, inner_toL2]
  fin_cases i <;>
    simp [constantField, direction, component, Fin.sum_univ_two, RCLike.inner_apply, mean]

theorem mean_toL2 (v : C(Torus, Plane)) (i : Fin 2) :
    mean (toL2 v) i = (component (∫ q, v q ∂haar) i : ℂ) := by
  have hi : Integrable (fun q => v q) haar :=
    v.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace v)
  change (∫ q, toL2 v i q ∂haar) = _
  rw [integral_congr_ae (toL2_component_ae v i), integral_complex_ofReal]
  congr 1
  fin_cases i
  · exact (fst_integral hi).symm
  · exact (snd_integral hi).symm

/-- Every profile in the statement contributes zero to both momentum observations. -/
theorem profile_observation_zero {ω : Set Torus} {g : Fin 2 → C(Torus, Plane)}
    (hg : Profiles ω g) (i j : Fin 2) :
    pairing (toL2 (g j)) (toL2 (constantField (direction i))) = 0 := by
  rw [pairing_coordinate, mean_toL2, hg.2.2.2.2 j]
  fin_cases i <;> simp [component]

theorem pairing_add_left (u v w : L2) : pairing (u+v) w = pairing u w + pairing v w := by
  simp [pairing,inner_add_left]

def observation (v : L2) : L2 →L[ℝ] ℝ :=
  Complex.reCLM.comp ((innerSL ℂ v).restrictScalars ℝ)

@[simp] theorem observation_apply (v u : L2) : observation v u = pairing u v :=
  inner_re_symm (𝕜 := ℂ) v u

theorem pairing_smul_left (a : ℝ) (u v : L2) : pairing (a • u) v = a * pairing u v := by
  simpa only [observation_apply,smul_eq_mul] using (observation v).map_smul a u

theorem total_force_observation {ω : Set Torus} {g : Fin 2 → C(Torus, Plane)}
    (hg : Profiles ω g) (f : ℝ → L2) (c : Fin 2 → ℝ → ℝ) (t : ℝ) (i : Fin 2) :
    pairing (totalForce f g c t) (toL2 (constantField (direction i))) = (mean (f t) i).re := by
  simp only [totalForce,forcing,Fin.sum_univ_two,pairing_add_left,pairing_smul_left,
    profile_observation_zero hg,mul_zero,add_zero]
  exact pairing_coordinate _ i

theorem constantField_divergence (v : Plane) (x : Plane) :
    divergence (lift (constantField v)) x = 0 := by
  simp [divergence, lift, constantField]

theorem negativeLaplacian_constant (v : Plane) (x : Plane) :
    negativeLaplacian (fun _ => v) x = 0 := by
  simp [negativeLaplacian]

@[simp] theorem diffusion_constant (u : L2) (v : Plane) :
    diffusion u (constantField v) = 0 := by
  simp [diffusion, lift_constantField, negativeLaplacian_constant, component]

@[simp] theorem transport_constant (u : L2) (v : Plane) :
    transport u (constantField v) = 0 := by
  simp [transport, lift_constantField, component]

@[simp] theorem testedRHS_constant (ν : ℝ) (u h : L2) (v : Plane) :
    testedRHS ν u h (constantField v) = pairing h (toL2 (constantField v)) := by
  simp [testedRHS]

/-- No conservation law is assumed. It follows by using a constant
solenoidal field in the actual weak momentum equation. -/
theorem constant_test_balance {ν T : ℝ} {u h : ℝ → L2}
    (hu : Momentum ν T u h) (v : Plane) :
    IntegrableOn (fun s => pairing (h s) (toL2 (constantField v))) (Icc 0 T) ∧
    ∀ t ∈ Icc 0 T,
      pairing (u t) (toL2 (constantField v)) =
        pairing (u 0) (toL2 (constantField v)) +
          ∫ s in (0 : ℝ)..t, pairing (h s) (toL2 (constantField v)) := by
  simpa only [testedRHS_constant] using
    hu (constantField v) (constantField_smooth v) (constantField_divergence v)

/-- An energy solution has the prescribed initial momentum in this balance. -/
theorem solution_constant_test_balance {ν T : ℝ} {u₀ : L2} {u h : ℝ → L2}
    (hu : Solution ν T u₀ h u) (v : Plane) (t : ℝ) (ht : t ∈ Icc 0 T) :
    pairing (u t) (toL2 (constantField v)) =
      pairing u₀ (toL2 (constantField v)) +
        ∫ s in (0 : ℝ)..t, pairing (h s) (toL2 (constantField v)) := by
  simpa only [hu.initial] using (constant_test_balance hu.momentum v).2 t ht

/-- Exact observation of a constant test field forces the target to have
the same momentum component as the controlled solution at the terminal time. -/
theorem projection_compatibility {ν T : ℝ} (hT : 0 ≤ T)
    {u₀ target : L2} {u h : ℝ → L2} (hu : Solution ν T u₀ h u)
    {E : Submodule ℝ L2} (hE : SameProjection E (u T) target)
    (v : Plane) (hv : toL2 (constantField v) ∈ E) :
    pairing target (toL2 (constantField v)) =
      pairing u₀ (toL2 (constantField v)) +
        ∫ s in (0 : ℝ)..T, pairing (h s) (toL2 (constantField v)) := by
  rw [← hE _ hv]
  exact solution_constant_test_balance hu v T ⟨hT,le_rfl⟩

/-- The two actual spatial mean coordinates evolve under the prescribed
force alone. There is no contribution from the localized profiles. -/
theorem coordinate_mean_balance {ν T : ℝ} {u₀ : L2} {u f : ℝ → L2}
    {ω : Set Torus} {g : Fin 2 → C(Torus, Plane)}
    (hg : Profiles ω g) (c : Fin 2 → ℝ → ℝ)
    (hu : Solution ν T u₀ (totalForce f g c) u)
    (i : Fin 2) (t : ℝ) (ht : t ∈ Icc 0 T) :
    (mean (u t) i).re = (mean u₀ i).re +
      ∫ s in (0 : ℝ)..t, (mean (f s) i).re := by
  simpa only [pairing_coordinate,total_force_observation hg] using
    solution_constant_test_balance hu (direction i) t ht

/-- Exact projection onto a space containing the constant coordinate
fields imposes the necessary mean compatibility on the target. -/
theorem projection_mean_compatibility {ν T : ℝ} (hT : 0 ≤ T)
    {u₀ target : L2} {u f : ℝ → L2}
    {ω : Set Torus} {g : Fin 2 → C(Torus, Plane)}
    (hg : Profiles ω g) (c : Fin 2 → ℝ → ℝ)
    (hu : Solution ν T u₀ (totalForce f g c) u)
    {E : Submodule ℝ L2} (hE : SameProjection E (u T) target)
    (hconstants : ∀ i : Fin 2, toL2 (constantField (direction i)) ∈ E) :
    ∀ i : Fin 2, (mean target i).re = (mean u₀ i).re +
      ∫ s in (0 : ℝ)..T, (mean (f s) i).re := by
  intro i
  simpa only [pairing_coordinate,total_force_observation hg] using
    projection_compatibility hT hu hE (direction i) (hconstants i)

end ControlFoundations.Momentum
