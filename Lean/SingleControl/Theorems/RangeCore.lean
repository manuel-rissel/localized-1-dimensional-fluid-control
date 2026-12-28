module
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Restricting a linear observation to its effective range

Let P be the projection onto the admissible terminal variations. We choose
coordinates on E = L(range P) and recenter the observation at the target.
When E vanishes any nonzero variation yields a scalar test by Hahn–Banach.
-/

@[expose] public noncomputable section
namespace SingleControl.Theorems.RangeReduction
open scoped ContDiff

variable {X F : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  (P : X →L[ℝ] X) (L : X →L[ℝ] F)

/-- The full image of the admissible variations, with its induced norm. -/
abbrev image := LinearMap.range (L.comp P).toLinearMap

theorem image_eq : image P L = Submodule.map L.toLinearMap (LinearMap.range P.toLinearMap) :=
  LinearMap.range_comp P.toLinearMap L.toLinearMap

variable [FiniteDimensional ℝ F]

def coordinates : image P L ≃L[ℝ] (Fin (Module.finrank ℝ (image P L)) → ℝ) :=
  (Module.finBasis ℝ (image P L)).equivFun.toContinuousLinearEquiv

def compressed : X →L[ℝ] (Fin (Module.finrank ℝ (image P L)) → ℝ) :=
  (coordinates P L).toContinuousLinearMap.comp (L.comp P).rangeRestrict

theorem compressed_value (x : X) :
    ((coordinates P L).symm (compressed P L x)).val = L (P x) := by
  change ((coordinates P L).symm (coordinates P L ((L.comp P).rangeRestrict x))).val = _
  rw [ContinuousLinearEquiv.symm_apply_apply]
  rfl

theorem compressed_onto (hp : ∀ x, P (P x) = P x)
    (z : Fin (Module.finrank ℝ (image P L)) → ℝ) :
    ∃ x : X, P x = x ∧ compressed P L x = z := by
  obtain ⟨x,hx⟩ := ((coordinates P L).symm z).property
  refine ⟨P x, hp x, (coordinates P L).symm.injective (Subtype.ext ?_)⟩
  rw [compressed_value, hp]
  exact hx

theorem compressed_eq_iff (x v : X) (hx : P (x-v) = x-v) :
    compressed P L (x-v) = compressed P L (v-v) ↔ L x = L v := by
  rw [← (coordinates P L).symm.injective.eq_iff, ← Subtype.val_inj,
    compressed_value, compressed_value, hx, sub_self, map_zero, map_zero, map_sub, sub_eq_zero]

/-- For zero effective range the requested equality is automatic. -/
theorem zero_image (hz : Module.finrank ℝ (image P L) = 0)
    (x v : X) (hx : P (x-v) = x-v) : L x = L v := by
  let : Subsingleton (image P L) := Module.finrank_zero_iff.mp hz
  have he : (L.comp P).rangeRestrict (x-v) = 0 := Subsingleton.elim _ _
  have h : L (P (x-v)) = 0 := congrArg Subtype.val he
  rwa [hx, map_sub, sub_eq_zero] at h

/-- An onto scalar observation from any single nonzero admissible variation. -/
theorem scalar_test {w : X} (hw : P w = w) (hn : w ≠ 0) :
    ∃ A : X →L[ℝ] (Fin 1 → ℝ), A w ≠ 0 ∧ ∀ y, ∃ x, P x = x ∧ A x = y := by
  obtain ⟨g,_,hg⟩ := exists_dual_vector ℝ w (norm_ne_zero_iff.mpr hn)
  have he : g w = ‖w‖ := hg
  have h0 : g w ≠ 0 := he ▸ norm_ne_zero_iff.mpr hn
  let A : X →L[ℝ] (Fin 1 → ℝ) := ContinuousLinearMap.pi (fun _ => g)
  refine ⟨A, fun h => h0 (congrFun h 0), fun y => ?_⟩
  refine ⟨(y 0 / g w) • w, by rw [map_smul, hw], ?_⟩
  funext i
  fin_cases i
  change g ((y 0 / g w) • w) = y 0
  rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ h0]

/-- We can always choose a positive number of test rows.
They need only imply the desired matching on the target fibre. -/
theorem reduce (hp : ∀ x, P (P x) = P x) {w : X} (hw : P w = w) (hn : w ≠ 0) :
    ∃ n : ℕ, 1 ≤ n ∧ ∃ A : X →L[ℝ] (Fin n → ℝ),
      (∀ z, ∃ x, P x = x ∧ A x = z) ∧
      (∀ x v, P (x-v) = x-v → A (x-v) = A (v-v) → L x = L v) := by
  by_cases hz : Module.finrank ℝ (image P L) = 0
  · obtain ⟨A,_,ha⟩ := scalar_test P hw hn
    exact ⟨1,le_rfl,A,ha,fun x v hx _ => zero_image P L hz x v hx⟩
  · exact ⟨_,Nat.one_le_iff_ne_zero.mpr hz,compressed P L,compressed_onto P L hp,
      fun x v hx => (compressed_eq_iff P L x v hx).mp⟩

omit [FiniteDimensional ℝ F] in
theorem recentered (v : X) :
    ContDiff ℝ 1 (fun x => L (x-v)) ∧ fderiv ℝ (fun x => L (x-v)) v = L := by
  simp_rw [map_sub]
  exact ⟨L.contDiff.sub contDiff_const, (L.hasFDerivAt.sub_const (L v)).fderiv⟩

end SingleControl.Theorems.RangeReduction
