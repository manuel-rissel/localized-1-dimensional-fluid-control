module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.BoundedLipschitzFlow
public import FlowAnalysis.LocalizedProjectedSpanning

@[expose] public section

/-!
# Constructed complete flows for actual smooth periodic planar fields

Periodicity reduces uniform bounds for the field and its genuine derivative
to the compact unit cell. The mean-value theorem then gives a global Lipschitz
constant. These proved bounds instantiate the complete-flow construction.
-/

noncomputable section

namespace FlowAnalysis.PeriodicForwardFlow

open Set Periodization LocalTorusForcing TorusFourier
open scoped NNReal

abbrev Plane := ℝ × ℝ

theorem periodic_eq_representative {F : Type*} (g : Plane → F)
    (hp : ∀ p n, g (p + shift 1 n) = g p) (p : Plane) :
    g p = g (representative 1 p) := by
  simpa only [representative, sub_add_cancel] using
    hp (representative 1 p) (⌊p.1 / 1⌋, ⌊p.2 / 1⌋)

theorem exists_uniform_bound {F : Type*} [NormedAddCommGroup F]
    (g : Plane → F) (hg : Continuous g)
    (hp : ∀ p n, g (p + shift 1 n) = g p) :
    ∃ M : ℝ≥0, ∀ p, ‖g p‖ ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_cell 1).exists_bound_of_continuousOn hg.continuousOn
  refine ⟨⟨max M 0, le_max_right _ _⟩, fun p => ?_⟩
  rw [periodic_eq_representative g hp]
  exact (hM (representative 1 p) (representative_mem_cell zero_lt_one p)).trans
    (le_max_left _ _)

theorem fderiv_periodic {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : Plane → F) (hp : ∀ p n, g (p + shift 1 n) = g p)
    (p : Plane) (n : Lattice) :
    fderiv ℝ g (p + shift 1 n) = fderiv ℝ g p := by
  rw [← fderiv_comp_add_right]
  congr 1
  exact funext (fun x => hp x n)

theorem exists_global_lipschitz {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : Plane → F)
    (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hp : ∀ p n, g (p + shift 1 n) = g p) :
    ∃ K : ℝ≥0, LipschitzWith K g := by
  obtain ⟨K, hK⟩ := exists_uniform_bound (fderiv ℝ g)
    (hg.continuous_fderiv (by simp)) (fderiv_periodic g hp)
  refine ⟨K, lipschitzWith_of_nnnorm_fderiv_le (hg.differentiable (by simp)) ?_⟩
  intro p
  exact_mod_cast hK p

/-- The vector field itself is the input; no flow or quantitative bound is
part of the data. -/
structure Field where
  value : Plane → Plane
  smooth : ContDiff ℝ (⊤ : ℕ∞) value
  periodic : ∀ p n, value (p + shift 1 n) = value p

def speedBound (Z : Field) : ℝ≥0 :=
  Classical.choose (exists_uniform_bound Z.value Z.smooth.continuous Z.periodic)

theorem norm_le_speedBound (Z : Field) (p : Plane) : ‖Z.value p‖ ≤ speedBound Z :=
  Classical.choose_spec (exists_uniform_bound Z.value Z.smooth.continuous Z.periodic) p

def lipschitzConstant (Z : Field) : ℝ≥0 :=
  Classical.choose (exists_global_lipschitz Z.value Z.smooth Z.periodic)

theorem value_lipschitz (Z : Field) : LipschitzWith (lipschitzConstant Z) Z.value :=
  Classical.choose_spec (exists_global_lipschitz Z.value Z.smooth Z.periodic)

def flow (Z : Field) (t : ℝ) (p : Plane) : Plane :=
  BoundedLipschitzFlow.flow Z.value (speedBound Z) (lipschitzConstant Z)
    (value_lipschitz Z) (norm_le_speedBound Z) t p

theorem flow_zero (Z : Field) (p : Plane) : flow Z 0 p = p :=
  BoundedLipschitzFlow.flow_zero _ _ _ _ _ p

theorem flow_hasDerivAt (Z : Field) (t : ℝ) (p : Plane) :
    HasDerivAt (fun s => flow Z s p) (Z.value (flow Z t p)) t :=
  BoundedLipschitzFlow.flow_hasDerivAt _ _ _ _ _ t p

theorem flow_add (Z : Field) (s t : ℝ) (p : Plane) :
    flow Z (s + t) p = flow Z s (flow Z t p) :=
  BoundedLipschitzFlow.flow_add _ _ _ _ _ s t p

theorem flow_neg_left (Z : Field) (t : ℝ) (p : Plane) :
    flow Z (-t) (flow Z t p) = p :=
  BoundedLipschitzFlow.flow_neg_left _ _ _ _ _ t p

theorem flow_neg_right (Z : Field) (t : ℝ) (p : Plane) :
    flow Z t (flow Z (-t) p) = p :=
  BoundedLipschitzFlow.flow_neg_right _ _ _ _ _ t p

theorem flow_continuous (Z : Field) : Continuous (fun q : ℝ × Plane => flow Z q.1 q.2) :=
  BoundedLipschitzFlow.flow_continuous _ _ _ _ _

theorem flow_dist_le (Z : Field) (t : ℝ) (p q : Plane) :
    dist (flow Z t p) (flow Z t q) ≤
      dist p q * Real.exp ((lipschitzConstant Z : ℝ) * |t|) :=
  BoundedLipschitzFlow.flow_dist_le _ _ _ _ _ t p q

theorem flow_contDiff_time (Z : Field) (p : Plane) :
    ContDiff ℝ (⊤ : ℕ∞) (fun t => flow Z t p) :=
  BoundedLipschitzFlow.flow_contDiff_time _ _ _ _ _ Z.smooth p

theorem flow_shift (Z : Field) (t : ℝ) (p : Plane) (n : Lattice) :
    flow Z t (p + shift 1 n) = flow Z t p + shift 1 n :=
  BoundedLipschitzFlow.flow_translation _ _ _ _ _ (shift 1 n)
    (fun x => Z.periodic x n) t p

def flowHomeomorph (Z : Field) (t : ℝ) : Plane ≃ₜ Plane :=
  BoundedLipschitzFlow.flowHomeomorph Z.value (speedBound Z) (lipschitzConstant Z)
    (value_lipschitz Z) (norm_le_speedBound Z) t

/-- Every projected localized source provides a vector field satisfying all
assumptions of the complete-flow
construction. -/
def projectedField {ω : Set Torus} (s : LocalizedProjectedSpanning.Source ω) : Field where
  value := LocalizedProjectedSpanning.velocity s
  smooth := LocalizedProjectedSpanning.velocity_contDiff s
  periodic := LocalizedProjectedSpanning.velocity_periodic s

theorem projectedFlow_hasDerivAt {ω : Set Torus}
    (s : LocalizedProjectedSpanning.Source ω) (t : ℝ) (p : Plane) :
    HasDerivAt (fun r => flow (projectedField s) r p)
      (LocalizedProjectedSpanning.velocity s (flow (projectedField s) t p)) t :=
  flow_hasDerivAt (projectedField s) t p

end FlowAnalysis.PeriodicForwardFlow

end
