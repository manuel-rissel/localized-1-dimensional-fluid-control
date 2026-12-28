module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.PeriodicData
public import FlowAnalysis.PeriodRealSobolev
public import FlowAnalysis.FourierSobolevEnergy

/-!
# The physical Fourier norm on the torus of period 2π

The independent statement uses the two circle characters separately and
indexes them by pairs of integers. The Sobolev construction uses the
product character and indexes it by functions on Fin 2. Reindexing both
summability and the squared norm identifies the two definitions, with the
area factor for ordinary volume.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.SobolevNorm

open MeasureTheory FlowAnalysis ControlFoundations.Registry FourierLeray PeriodRealSobolev
open scoped ComplexConjugate ENNReal

def frequency : ℤ × ℤ ≃ Frequency where
  toFun k := ![k.1,k.2]
  invFun k := (k 0,k 1)
  left_inv _ := rfl
  right_inv k := by funext i; fin_cases i <;> rfl

theorem character_eq (k : ℤ × ℤ) (q : Torus) :
    PeriodFourier.character period_pos (-frequency k) q =
      conj (fourier k.1 (q 0) * fourier k.2 (q 1)) := by
  obtain ⟨p,rfl⟩ := PeriodGeometry.toTorus_surjective period q
  rw [PeriodFourier.character_toTorus,map_mul,← fourier_neg,← fourier_neg]
  change _ = fourier (-k.1) (p.1 : AddCircle period) *
    fourier (-k.2) (p.2 : AddCircle period)
  rw [fourier_coe_apply,fourier_coe_apply]
  rfl

theorem coefficient_eq (u : L2) (k : ℤ × ℤ) (i : Fin 2) :
    PeriodL2.coefficient period_pos u (frequency k) i = coeff u k i := by
  change (∫ q, PeriodFourier.character period_pos (-frequency k) q *
    u i q ∂haar) = _
  simp only [character_eq,coeff]

theorem weight_sq (r : ℕ) (k : ℤ × ℤ) :
    PeriodRealWeights.weight period (r : ℝ) (frequency k) ^ 2 = (1 + waveSq k) ^ r := by
  rw [period,PeriodRealWeights.weight_two_pi,FourierSobolevEnergy.sobolevWeight_nat_sq,
    squaredFrequency, Fin.sum_univ_two]
  rfl

def weighted (r : ℕ) (u : L2) (k : Frequency) : Coefficient :=
  (PeriodRealWeights.weight period (r : ℝ) k : ℂ) • PeriodL2.coefficient period_pos u k

theorem term_eq (r : ℕ) (u : L2) (k : ℤ × ℤ) :
    hsTerm r u k = ‖weighted r u (frequency k)‖ ^ 2 := by
  rw [weighted,norm_smul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (PeriodRealWeights.weight_pos _ _ _),mul_pow,
    weight_sq,PiLp.norm_sq_eq_of_L2]
  simp only [hsTerm,coefficient_eq]

theorem memHs_iff_subspace (r : ℕ) (u : L2) :
    MemHs r u ↔ u ∈ subspace period_pos (r : ℝ) := by
  refine Iff.trans ?_ (mem_subspace_iff_physical period_pos (r : ℝ)
    (Nat.cast_nonneg r) u).symm
  change Summable (hsTerm r u) ↔ Memℓp (weighted r u) 2
  rw [memℓp_gen_iff (by norm_num)]
  have he : hsTerm r u = (fun k => ‖weighted r u k‖ ^ 2) ∘ frequency :=
    funext (term_eq r u)
  rw [he,frequency.summable_iff]
  norm_num

/-- Sobolev membership requires summability of the actual series. -/
theorem memHs_iff (r : ℕ) (u : L2) :
    MemHs r u ↔ ∃ h : Space period_pos (r : ℝ), h.val = u := by
  rw [memHs_iff_subspace]
  constructor
  · intro h
    exact ⟨⟨u,h⟩,rfl⟩
  · rintro ⟨h,rfl⟩
    exact h.property

theorem memHs (r : ℕ) (h : Space period_pos (r : ℝ)) : MemHs r h.val :=
  (memHs_iff r _).mpr ⟨h,rfl⟩

theorem tsum_eq (r : ℕ) (h : Space period_pos (r : ℝ)) :
    (∑' k, hsTerm r h.val k) = physicalNorm period_pos (r : ℝ) (Nat.cast_nonneg r) h ^ 2 := by
  rw [physicalNorm_sq]
  have he : hsTerm r h.val = (fun k => ‖weighted r h.val k‖ ^ 2) ∘ frequency :=
    funext (term_eq r h.val)
  exact (congrArg (fun f : ℤ × ℤ → ℝ => ∑' k, f k) he).trans
    (frequency.tsum_eq (fun k => ‖weighted r h.val k‖ ^ 2))

/-- The factor 2π converts the probability norm into the norm for area
measure. Both norms use the same inhomogeneous Fourier weights. -/
theorem hsNorm_eq (r : ℕ) (h : Space period_pos (r : ℝ)) :
    hsNorm r h.val = volumeNorm period_pos (r : ℝ) (Nat.cast_nonneg r) h := by
  have hnonneg : 0 ≤ physicalNorm period_pos (r : ℝ) (Nat.cast_nonneg r) h :=
    norm_nonneg _
  exact congrArg (fun t => period * t)
    ((congrArg Real.sqrt (tsum_eq r h)).trans (Real.sqrt_sq hnonneg))

end ControlFoundations.SobolevNorm
