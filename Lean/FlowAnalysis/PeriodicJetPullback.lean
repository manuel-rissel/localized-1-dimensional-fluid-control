module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.DifferentiatedPullback
public import FlowAnalysis.TorusL2Pullback

@[expose] public section

/-!
# Same-order physical derivative energies for actual torus pullbacks

The transported planar point need not stay inside the chosen unit cell.
Consequently one cannot assume the planar lift preserves the cell-restricted
Lebesgue measure.  Instead, the periodic derivative densities are descended
to the actual quotient torus; Haar measure preservation there proves the
required identity for the cell integrals.  Combined with pointwise jet
estimates, this yields a genuine same-order physical derivative-energy bound
with a constant chosen before the endpoint field.

The energy here uses operator norms of iterated Frechet derivatives.  Its
comparison with the project's coordinate-derivative Fourier Sobolev norm,
and measure preservation of the eventual constructed flow, are separate
obligations; neither is assumed to be a conclusion of this module.
-/

noncomputable section

namespace FlowAnalysis.PeriodicJetPullback

open Set MeasureTheory Periodization LocalTorusForcing TorusFourier DifferentiatedPullback

abbrev Plane := ℝ × ℝ

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem iteratedFDeriv_shift (v : Plane → V)
    (hp : ∀ p n, v (p + shift 1 n) = v p) (j : ℕ) (p : Plane) (n : Lattice) :
    iteratedFDeriv ℝ j v (p + shift 1 n) = iteratedFDeriv ℝ j v p := by
  rw [← iteratedFDeriv_comp_add_right]
  congr 1
  exact funext (fun x => hp x n)

def jetDensity (j : ℕ) (v : Plane → V) (hv : ContDiff ℝ (⊤ : ℕ∞) v)
    (hp : ∀ p n, v (p + shift 1 n) = v p) : C(Torus, ℝ) :=
  descendPeriodic (fun p => ‖iteratedFDeriv ℝ j v p‖ ^ 2)
    (fun y x => by
      simpa only [shift, Int.cast_one, Int.cast_zero, one_mul, mul_one, mul_zero,
        Prod.mk_add_mk, add_zero] using
        congrArg (fun T => ‖T‖ ^ 2) (iteratedFDeriv_shift v hp j (x, y) (1, 0)))
    (fun x y => by
      simpa only [shift, Int.cast_one, Int.cast_zero, one_mul, mul_one, mul_zero,
        Prod.mk_add_mk, add_zero] using
        congrArg (fun T => ‖T‖ ^ 2) (iteratedFDeriv_shift v hp j (x, y) (0, 1)))
    (((contDiff_infty.mp hv j).continuous_iteratedFDeriv le_rfl).norm.pow 2)

@[simp] theorem jetDensity_toTorus (j : ℕ) (v : Plane → V)
    (hv : ContDiff ℝ (⊤ : ℕ∞) v) (hp : ∀ p n, v (p + shift 1 n) = v p) (p : Plane) :
    jetDensity j v hv hp (toTorus p) = ‖iteratedFDeriv ℝ j v p‖ ^ 2 := rfl

theorem integral_jetDensity (j : ℕ) (v : Plane → V)
    (hv : ContDiff ℝ (⊤ : ℕ∞) v) (hp : ∀ p n, v (p + shift 1 n) = v p) :
    (∫ q : Torus, jetDensity j v hv hp q) =
      ∫ p in cell 1, ‖iteratedFDeriv ℝ j v p‖ ^ 2 := by
  simpa only [zero_add, jetDensity_toTorus, cell, Prod.mk_zero_zero] using
    TorusIntegration.integral_eq_cell _ (jetDensity j v hv hp).continuous 0 0

/-- This change-of-variables identity is on the actual quotient.  It makes
no assertion that the planar lift maps the unit cell to itself. -/
theorem integral_transported_derivative_sq (Φ : Plane → Plane) (Ψ : C(Torus, Torus))
    (hΨ : MeasurePreserving Ψ (volume : Measure Torus) volume)
    (hlift : ∀ p, toTorus (Φ p) = Ψ (toTorus p))
    (j : ℕ) (v : Plane → V) (hv : ContDiff ℝ (⊤ : ℕ∞) v)
    (hp : ∀ p n, v (p + shift 1 n) = v p) :
    (∫ p in cell 1, ‖iteratedFDeriv ℝ j v (Φ p)‖ ^ 2) =
      ∫ p in cell 1, ‖iteratedFDeriv ℝ j v p‖ ^ 2 := by
  have heq (p : Plane) :
      jetDensity j v hv hp (Ψ (toTorus p)) = ‖iteratedFDeriv ℝ j v (Φ p)‖ ^ 2 := by
    rw [← hlift p, jetDensity_toTorus]
  have hcell := TorusIntegration.integral_eq_cell
    (fun q => jetDensity j v hv hp (Ψ q))
    ((jetDensity j v hv hp).continuous.comp Ψ.continuous) 0 0
  simp only [zero_add, heq] at hcell
  rw [← show (Set.Icc ((0 : ℝ), 0) (1, 1)) = cell 1 from rfl]
  rw [← hcell, TorusL2Pullback.integral_comp Ψ hΨ (jetDensity j v hv hp)]
  exact integral_jetDensity j v hv hp

theorem integrable_jet_derivative_sq (j : ℕ) (v : Plane → V)
    (hv : ContDiff ℝ (⊤ : ℕ∞) v) :
    IntegrableOn (fun p => ‖iteratedFDeriv ℝ j v p‖ ^ 2) (cell 1) :=
  (((contDiff_infty.mp hv j).continuous_iteratedFDeriv le_rfl).norm.pow 2).continuousOn.integrableOn_compact
    (isCompact_cell 1)

theorem integral_transported_jetSquareSum (Φ : Plane → Plane)
    (hΦ : Continuous Φ) (Ψ : C(Torus, Torus))
    (hΨ : MeasurePreserving Ψ (volume : Measure Torus) volume)
    (hlift : ∀ p, toTorus (Φ p) = Ψ (toTorus p))
    (n : ℕ) (v : Plane → V) (hv : ContDiff ℝ (⊤ : ℕ∞) v)
    (hp : ∀ p n, v (p + shift 1 n) = v p) :
    (∫ p in cell 1, jetSquareSum n v (Φ p)) =
      jetEnergy (volume.restrict (cell 1)) n v := by
  unfold jetSquareSum jetEnergy
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro j _
    exact integral_transported_derivative_sq Φ Ψ hΨ hlift j v hv hp
  · intro j _
    exact ((((contDiff_infty.mp hv j).continuous_iteratedFDeriv le_rfl).comp hΦ).norm.pow 2).continuousOn.integrableOn_compact (isCompact_cell 1)

/-- A same-order integral estimate for smooth periodic endpoint fields and
a genuine volume-preserving map of the quotient torus. -/
theorem exists_periodic_weighted_derivative_energy_bound
    (A : Plane → V →L[ℝ] W) (Φ : Plane → Plane)
    (hA : ContDiff ℝ (⊤ : ℕ∞) A) (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ)
    (Ψ : C(Torus, Torus)) (hΨ : MeasurePreserving Ψ (volume : Measure Torus) volume)
    (hlift : ∀ p, toTorus (Φ p) = Ψ (toTorus p)) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (v : Plane → V), ContDiff ℝ (⊤ : ℕ∞) v →
      (∀ p k, v (p + shift 1 k) = v p) →
      (∫ p in cell 1, ‖iteratedFDeriv ℝ n (fun x => A x (v (Φ x))) p‖ ^ 2) ≤
        C * jetEnergy (volume.restrict (cell 1)) n v := by
  obtain ⟨C, hC, hb⟩ :=
    exists_pointwise_square_bound A Φ hA hΦ (cell 1) (isCompact_cell 1) n
  refine ⟨C, hC, ?_⟩
  intro v hv hp
  have hout := integrable_jet_derivative_sq n (fun x => A x (v (Φ x)))
    (hA.clm_apply (hv.comp hΦ))
  have hjp : IntegrableOn (fun p => jetSquareSum n v (Φ p)) (cell 1) := by
    apply integrable_finsetSum
    intro j _
    exact ((((contDiff_infty.mp hv j).continuous_iteratedFDeriv le_rfl).comp
      hΦ.continuous).norm.pow 2).continuousOn.integrableOn_compact (isCompact_cell 1)
  calc
    _ ≤ ∫ p in cell 1, C * jetSquareSum n v (Φ p) :=
      setIntegral_mono_on hout (hjp.const_mul C) (isCompact_cell 1).measurableSet
        (fun p hpK => hb v hv p hpK)
    _ = _ := by
      rw [integral_const_mul,
        integral_transported_jetSquareSum Φ hΦ.continuous Ψ hΨ hlift n v hv hp]

/-- The bound controls the complete physical jet energy through n, and
chooses its constant independently of the periodic endpoint field. -/
theorem exists_periodic_weighted_jetEnergy_bound
    (A : Plane → V →L[ℝ] W) (Φ : Plane → Plane)
    (hA : ContDiff ℝ (⊤ : ℕ∞) A) (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ)
    (Ψ : C(Torus, Torus)) (hΨ : MeasurePreserving Ψ (volume : Measure Torus) volume)
    (hlift : ∀ p, toTorus (Φ p) = Ψ (toTorus p)) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (v : Plane → V), ContDiff ℝ (⊤ : ℕ∞) v →
      (∀ p k, v (p + shift 1 k) = v p) →
      jetEnergy (volume.restrict (cell 1)) n (fun x => A x (v (Φ x))) ≤
        C * jetEnergy (volume.restrict (cell 1)) n v := by
  classical
  choose C hC hbound using fun j =>
    exists_periodic_weighted_derivative_energy_bound A Φ hA hΦ Ψ hΨ hlift j
  refine ⟨∑ j ∈ Finset.range (n + 1), C j,
    Finset.sum_nonneg (fun j _ => hC j), ?_⟩
  intro v hv hp
  calc
    _ ≤ ∑ j ∈ Finset.range (n + 1),
        C j * jetEnergy (volume.restrict (cell 1)) n v := by
      apply Finset.sum_le_sum
      intro j hj
      exact (hbound j v hv hp).trans (mul_le_mul_of_nonneg_left
        (jetEnergy_mono _ v (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))) (hC j))
    _ = _ := (Finset.sum_mul _ _ _).symm

end FlowAnalysis.PeriodicJetPullback
