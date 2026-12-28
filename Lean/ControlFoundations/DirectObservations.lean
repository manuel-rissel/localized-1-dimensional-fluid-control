module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.DirectCorrection
public import ControlFoundations.PhysicalObservations
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Which observations can be corrected by a last pulse?

A terminal error can be corrected in the observation coordinates exactly
when it annihilates every test in E orthogonal to both actuators. This
criterion allows tests fixed by conservation of momentum. In particular
the two actuators can be observed simultaneously, as can any subspace of
their real span.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.DirectCorrection

open Set Registry PhysicalObservations

/-- Real scalar amplitudes of the two physical velocity profiles. -/
def synthesis (g : Fin 2 → C(Torus,Plane)) : (Fin 2 → ℝ) →L[ℝ] L2 :=
  (Fintype.linearCombination ℝ (fun i => toL2 (g i))).toContinuousLinearMap

@[simp] theorem synthesis_apply (g : Fin 2 → C(Torus,Plane)) (b : Fin 2 → ℝ) :
    synthesis g b = ∑ i, b i • toL2 (g i) := rfl

theorem pairing_synthesis (g : Fin 2 → C(Torus,Plane)) (b : Fin 2 → ℝ) (e : L2) :
    pairing (synthesis g b) e = ∑ i, b i * pairing (toL2 (g i)) e := by
  rw [synthesis_apply, Fin.sum_univ_two, Fin.sum_univ_two, Momentum.pairing_add_left,
    Momentum.pairing_smul_left, Momentum.pairing_smul_left]

variable (E : Submodule ℝ L2) [FiniteDimensional ℝ E] (g : Fin 2 → C(Torus,Plane))

/-- A test that sees neither actuator must also see no endpoint error.
This necessary condition is sufficient by finite-dimensional duality. -/
theorem mem_range_of_annihilator (z : L2)
    (h : ∀ e ∈ E, (∀ i, pairing (toL2 (g i)) e = 0) → pairing z e = 0) :
    P E z ∈ ((P E).comp (synthesis g)).range := by
  let L : Fin 2 → E →ₗ[ℝ] ℝ := fun i =>
    ((Momentum.observation (toL2 (g i))).comp E.subtypeL).toLinearMap
  let K : E →ₗ[ℝ] ℝ := ((Momentum.observation z).comp E.subtypeL).toLinearMap
  have hker : (⨅ i, LinearMap.ker (L i)) ≤ LinearMap.ker K := by
    intro e he
    exact h e e.property (fun i => (Submodule.mem_iInf _).mp he i)
  obtain ⟨b,hb⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp
    (FiniteDimensional.mem_span_of_iInf_ker_le_ker hker)
  refine ⟨b,(sameProjection_iff E _ _).mp ?_⟩
  intro e he
  change pairing (synthesis g b) e = pairing z e
  rw [pairing_synthesis]
  have hp := LinearMap.congr_fun hb (⟨e,he⟩ : E)
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul] at hp
  exact hp

theorem mem_range_iff_annihilator (z : L2) :
    P E z ∈ ((P E).comp (synthesis g)).range ↔
      ∀ e ∈ E, (∀ i, pairing (toL2 (g i)) e = 0) → pairing z e = 0 := by
  refine ⟨?_,mem_range_of_annihilator E g z⟩
  rintro ⟨b,hb⟩ e he heq
  have hs : SameProjection E (synthesis g b) z := (sameProjection_iff E _ _).mpr hb
  rw [← hs e he,pairing_synthesis]
  simp only [heq,mul_zero,Finset.sum_const_zero]

/-- A transverse observation space allows correction of every error. -/
theorem mem_range_of_separating
    (h : ∀ e ∈ E, (∀ i, pairing (toL2 (g i)) e = 0) → e = 0) (z : L2) :
    P E z ∈ ((P E).comp (synthesis g)).range := by
  apply mem_range_of_annihilator E g z
  intro e he hz
  rw [h e he hz]
  simp [pairing]

omit [FiniteDimensional ℝ E] in
theorem separating_of_le_span
    (hE : E ≤ Submodule.span ℝ (Set.range fun i => toL2 (g i))) :
    ∀ e ∈ E, (∀ i, pairing (toL2 (g i)) e = 0) → e = 0 := by
  intro e he hz
  obtain ⟨b,hb⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp (hE he)
  have hbe : synthesis g b = e := hb
  have hself : pairing e e = 0 := by
    have h := pairing_synthesis g b e
    rw [hbe] at h
    simpa only [hz,mul_zero,Finset.sum_const_zero] using h
  have hn : ‖e‖^2 = 0 := (norm_sq_eq_re_inner (𝕜 := ℂ) e).trans hself
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hn)

/-- In particular, one may observe the two profiles themselves. -/
theorem mem_range_of_le_span
    (hE : E ≤ Submodule.span ℝ (Set.range fun i => toL2 (g i))) (z : L2) :
    P E z ∈ ((P E).comp (synthesis g)).range :=
  mem_range_of_separating E g (separating_of_le_span E g hE) z

end ControlFoundations.DirectCorrection
