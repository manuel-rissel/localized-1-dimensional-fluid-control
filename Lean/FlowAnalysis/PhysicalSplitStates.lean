module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.PhysicalForcedReference
public import FlowAnalysis.EndpointReplacement

@[expose] public section

/-!
# The literal smooth physical states of the ideal splitting scheme

Every ideal intermediate state is constructed as an actual smooth solenoidal
physical field: evolve the previous physical state freely and add the
left-endpoint projected force increment. The Fourier Sobolev recursion is
proved to be exactly its realization, using endpoint compatibility.

This identification is needed before applying actual free-flow energy
estimates at the splitting states. No stability or convergence is assumed.
-/

noncomputable section

namespace FlowAnalysis.PhysicalSplitStates

open Set RealSmoothSobolev TorusSobolev PhysicalStress
open CanonicalLinearizedProjection PhysicalForcedReference

abbrev Plane := ℝ × ℝ

def jumpField (F : Family) (Δ : ℝ) (k : ℕ) : SmoothField :=
  Δ • projectedField F ((k : ℝ) * Δ)

def jump (F : Family) (m : ℕ) (Δ : ℝ) (k : ℕ) : Sobolev (m : ℝ) :=
  realize m (jumpField F Δ k)

theorem jump_eq (F : Family) (m : ℕ) (Δ : ℝ) (k : ℕ) :
    jump F m Δ k = Δ • projection (m : ℝ)
      (realize m (field F ((k : ℝ) * Δ))) := by
  rw [jump, jumpField, map_smul, realize_projectedField]

theorem jumpField_divergence (F : Family) (Δ : ℝ) (k : ℕ) (p : Plane) :
    divergence (jumpField F Δ k : Plane → Plane) p = 0 := by
  rw [jumpField, PhysicalPhaseSpace.divergence_smul,
    projectedField_divergence, mul_zero]

def iterate {ν : ℝ} (D : SmoothFreeEvolution.Data ν) (F : Family)
    (Δ : ℝ) (v : SmoothField) : ℕ → SmoothField
  | 0 => v
  | k + 1 => D.curve (iterate D F Δ v k) Δ + jumpField F Δ k

@[simp] theorem iterate_zero {ν : ℝ} (D : SmoothFreeEvolution.Data ν)
    (F : Family) (Δ : ℝ) (v : SmoothField) : iterate D F Δ v 0 = v := rfl

theorem iterate_divergence {ν : ℝ} (D : SmoothFreeEvolution.Data ν)
    (F : Family) (Δ : ℝ) (v : SmoothField)
    (hv : ∀ p, divergence (v : Plane → Plane) p = 0) (k : ℕ) :
    ∀ p, divergence (iterate D F Δ v k : Plane → Plane) p = 0 := by
  induction k with
  | zero => exact hv
  | succ k ih =>
    intro p
    rw [iterate, PhysicalPhaseSpace.divergence_add,
      D.divergence _ ih Δ p, jumpField_divergence, add_zero]

theorem iterate_mem_smoothStates {ν : ℝ} (D : SmoothFreeEvolution.Data ν)
    (F : Family) (m : ℕ) (Δ : ℝ) (v : SmoothField)
    (hv : ∀ p, divergence (v : Plane → Plane) p = 0) (k : ℕ) :
    realize m (iterate D F Δ v k) ∈ PhysicalPhaseSpace.smoothStates m :=
  ⟨iterate D F Δ v k, iterate_divergence D F Δ v hv k, rfl⟩

/-- One physical step realizes to the actual free endpoint followed by the
same projected left-endpoint increment as in the ideal recursion. -/
theorem realize_iterate_succ {ν : ℝ} (D : SmoothFreeEvolution.Data ν)
    (F : Family) (m : ℕ) (Δ : ℝ) (hΔ : 0 ≤ Δ) (v : SmoothField)
    (hv : ∀ p, divergence (v : Plane → Plane) p = 0)
    (Φ : ℝ → Sobolev (m : ℝ) → Sobolev (m : ℝ))
    (hΦ : SmoothFreeEvolution.EndpointCompatible D m Φ) (k : ℕ) :
    realize m (iterate D F Δ v (k + 1)) =
      Φ Δ (realize m (iterate D F Δ v k)) + jump F m Δ k := by
  rw [iterate, map_add, hΦ Δ hΔ _ (iterate_divergence D F Δ v hv k)]
  rfl

/-- Every Sobolev splitting iterate is the realization of an explicitly
constructed actual smooth physical state. -/
theorem realize_iterate {ν : ℝ} (D : SmoothFreeEvolution.Data ν)
    (F : Family) (m : ℕ) (Δ : ℝ) (hΔ : 0 ≤ Δ) (v : SmoothField)
    (hv : ∀ p, divergence (v : Plane → Plane) p = 0)
    (Φ : ℝ → Sobolev (m : ℝ) → Sobolev (m : ℝ))
    (hΦ : SmoothFreeEvolution.EndpointCompatible D m Φ) (k : ℕ) :
    realize m (iterate D F Δ v k) =
      EndpointReplacement.splitIterate (fun p => Φ p.1 p.2) Δ
        (jump F m Δ) (realize m v) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [realize_iterate_succ D F m Δ hΔ v hv Φ hΦ k, ih]
    rfl

theorem splitMap_eq_realize_iterate {ν : ℝ} (D : SmoothFreeEvolution.Data ν)
    (F : Family) (m : ℕ) (Δ : ℝ) (hΔ : 0 ≤ Δ) (v : SmoothField)
    (hv : ∀ p, divergence (v : Plane → Plane) p = 0)
    (Φ : ℝ → Sobolev (m : ℝ) → Sobolev (m : ℝ))
    (hΦ : SmoothFreeEvolution.EndpointCompatible D m Φ) (n : ℕ) :
    EndpointReplacement.splitMap (fun p => Φ p.1 p.2)
      (EndpointReplacement.uniformSteps Δ (jump F m Δ) n) (realize m v) =
      realize m (iterate D F Δ v n) := by
  rw [EndpointReplacement.splitMap_uniformSteps]
  exact (realize_iterate D F m Δ hΔ v hv Φ hΦ n).symm

theorem mesh_time_mem {L : ℝ} (hL : 0 ≤ L) {n k : ℕ}
    (hn : 0 < n) (hk : k ≤ n) : (k : ℝ) * (L / (n : ℝ)) ∈ Icc (0 : ℝ) L := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  have hd : 0 ≤ L / (n : ℝ) := div_nonneg hL (Nat.cast_nonneg n)
  refine ⟨mul_nonneg (Nat.cast_nonneg k) hd, ?_⟩
  calc
    _ ≤ (n : ℝ) * (L / (n : ℝ)) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hd
    _ = L := by field_simp

/-- Availability of each actual projected force value gives availability of
the corresponding ideal mesh jump, with no integration hypothesis. -/
theorem mesh_jump_available (m : ℕ) (S : Reachability (Sobolev (m : ℝ)))
    (F : Family) {L : ℝ} (hL : 0 ≤ L) {n : ℕ} (hn : 0 < n)
    (hforce : ∀ t ∈ Icc (0 : ℝ) L,
      S.Available (projection (m : ℝ) (realize m (field F t)))) :
    ∀ k < n, S.Available (jump F m (L / (n : ℝ)) k) := by
  intro k hk
  rw [jump_eq]
  exact S.available_smul (hforce _ (mesh_time_mem hL hn hk.le)) _

end FlowAnalysis.PhysicalSplitStates
