module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.FourierLeray

@[expose] public section

/-!
# Transposing the two velocity components and the Fourier frequencies

The vector Fourier transform has two apparently different codomains: a pair
of scalar square-summable sequences, or one square-summable sequence of
Euclidean two-vectors.  This file constructs the actual linear isometric
equivalence between them.  Its norm proof is the finite/infinite summation
interchange, with square summability proved before the interchange is used.
-/

noncomputable section

namespace FlowAnalysis
namespace FourierTranspose

open FourierLeray

abbrev ScalarSequence := lp (fun _ : Frequency => ℂ) 2
abbrev ComponentSequences := PiLp 2 (fun _ : Fin 2 => ScalarSequence)

theorem square_summable {E : Frequency → Type*}
    [∀ k, NormedAddCommGroup (E k)] (u : lp E 2) :
    Summable (fun k => ‖u k‖ ^ 2) := by
  simpa using (lp.memℓp u).summable (by norm_num : 0 < (2 : ENNReal).toReal)

theorem norm_sq_eq_tsum {E : Frequency → Type*}
    [∀ k, NormedAddCommGroup (E k)] (u : lp E 2) :
    ‖u‖ ^ 2 = ∑' k, ‖u k‖ ^ 2 := by
  simpa using lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ENNReal).toReal) u

theorem bundle_memℓp (u : ComponentSequences) :
    Memℓp (fun k => WithLp.toLp 2 (fun i : Fin 2 => u i k)) (2 : ENNReal) := by
  apply memℓp_gen
  simpa [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two] using
    (square_summable (u 0)).add (square_summable (u 1))

/-- The actual sequence whose value at a frequency is the vector of coefficients. -/
def bundle (u : ComponentSequences) : FourierL2 :=
  ⟨fun k => WithLp.toLp 2 (fun i : Fin 2 => u i k), bundle_memℓp u⟩

@[simp] theorem bundle_apply (u : ComponentSequences) (k : Frequency) (i : Fin 2) :
    bundle u k i = u i k := rfl

theorem component_memℓp (u : FourierL2) (i : Fin 2) :
    Memℓp (fun k => u k i) (2 : ENNReal) := by
  apply memℓp_gen
  have hs : Summable (fun k => ‖u k i‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun k => sq_nonneg _)
      (fun k => pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le (u k) i) 2)
      (square_summable u)
  simpa using hs

/-- Extracting either component of a vector-valued square-summable sequence. -/
def unbundle (u : FourierL2) : ComponentSequences :=
  WithLp.toLp 2 (fun i => ⟨fun k => u k i, component_memℓp u i⟩)

@[simp] theorem unbundle_apply (u : FourierL2) (i : Fin 2) (k : Frequency) :
    unbundle u i k = u k i := rfl

@[simp] theorem unbundle_bundle (u : ComponentSequences) : unbundle (bundle u) = u := by
  ext i k
  rfl

@[simp] theorem bundle_unbundle (u : FourierL2) : bundle (unbundle u) = u := by
  ext k i
  rfl

theorem bundle_norm_sq (u : ComponentSequences) : ‖bundle u‖ ^ 2 = ‖u‖ ^ 2 := by
  rw [norm_sq_eq_tsum]
  simp_rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, bundle_apply]
  rw [(square_summable (u 0)).tsum_add (square_summable (u 1)),
    ← norm_sq_eq_tsum, ← norm_sq_eq_tsum]

theorem bundle_norm (u : ComponentSequences) : ‖bundle u‖ = ‖u‖ := by
  nlinarith [bundle_norm_sq u, norm_nonneg (bundle u), norm_nonneg u]

/-- Fubini for the two component indices and the Fourier frequency index,
as a genuine complex linear isometric equivalence of Hilbert spaces. -/
def equivalence : ComponentSequences ≃ₗᵢ[ℂ] FourierL2 where
  toFun := bundle
  invFun := unbundle
  left_inv := unbundle_bundle
  right_inv := bundle_unbundle
  map_add' u v := by ext k i; rfl
  map_smul' c u := by ext k i; rfl
  norm_map' := bundle_norm

@[simp] theorem equivalence_apply (u : ComponentSequences) (k : Frequency) (i : Fin 2) :
    equivalence u k i = u i k := rfl

@[simp] theorem equivalence_symm_apply (u : FourierL2) (i : Fin 2) (k : Frequency) :
    equivalence.symm u i k = u k i := rfl

end FourierTranspose
end FlowAnalysis
