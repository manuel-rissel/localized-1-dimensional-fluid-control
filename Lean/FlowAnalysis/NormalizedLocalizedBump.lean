module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.TorusMean
public import FlowAnalysis.ZeroMeanTests

@[expose] public section

/-!
# A normalized smooth bump in an arbitrary open torus control region

An actual normalized compact planar bump is periodized and descended to the
unit torus.  The proved unfolding formula identifies its Haar integral with
its planar integral.  Thus normalization and localization are conclusions.
-/

noncomputable section

namespace FlowAnalysis.NormalizedLocalizedBump

open Set MeasureTheory Periodization LocalTorusForcing TorusFourier
open KillingRigidity DistributionAffine2D TorusMean

abbrev Plane := ℝ × ℝ

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

structure Data (ω : Set Torus) where
  value : C(Torus, ℝ)
  smooth : ContDiff ℝ (⊤ : ℕ∞) (fun p : Plane => value (toTorus p))
  localized : tsupport value ⊆ ω
  nonnegative : ∀ q, 0 ≤ value q
  normalized : (∫ q : Torus, value q) = 1

theorem nonempty_data {ω : Set Torus} (hω : IsOpen ω) (hne : ω.Nonempty) :
    Nonempty (Data ω) := by
  have hpre : (toTorus ⁻¹' ω).Nonempty := by
    obtain ⟨q, hq⟩ := hne
    obtain ⟨p, rfl⟩ := toTorus_surjective q
    exact ⟨p, hq⟩
  obtain ⟨ψ, hψ, hψn, hψone⟩ :=
    ZeroMeanTests.exists_normalized_test (hω.preimage toTorus_continuous) hpre
  let φ := testOfSmoothCompact hψ.1 hψ.2.1 hψ.2.2
  refine ⟨⟨periodizedTest _ φ, ?_, ?_, ?_, ?_⟩⟩
  · exact contDiff_periodize zero_lt_one hψ.2.1 hψ.1
  · intro q hq
    obtain ⟨p, hp, rfl⟩ := periodizedTest_tsupport_subset_control _ φ hq
    exact hp
  · intro q
    obtain ⟨p, rfl⟩ := toTorus_surjective q
    change 0 ≤ ∑ᶠ n : Lattice, ψ (p + shift 1 n)
    exact finsum_nonneg (fun n => hψn _)
  · exact (periodizedTest_integral φ).trans hψone

def ofOpen {ω : Set Torus} (hω : IsOpen ω) (hne : ω.Nonempty) : Data ω :=
  Classical.choice (nonempty_data hω hne)

def lift {ω : Set Torus} (d : Data ω) (p : Plane) : ℝ := d.value (toTorus p)

theorem lift_contDiff {ω : Set Torus} (d : Data ω) :
    ContDiff ℝ (⊤ : ℕ∞) (lift d) := d.smooth

theorem lift_periodic {ω : Set Torus} (d : Data ω) (p : Plane) (k : Lattice) :
    lift d (p + shift 1 k) = lift d p := by simp only [lift, toTorus_shift]

theorem lift_integral {ω : Set Torus} (d : Data ω) :
    (∫ p in cell 1, lift d p) = 1 := by
  have h := TorusIntegration.integral_eq_cell d.value d.value.continuous 0 0
  have h' : (∫ p in cell 1, lift d p) = ∫ q : Torus, d.value q := by
    change (∫ p in Icc ((0 : ℝ), (0 : ℝ)) (1, 1), d.value (toTorus p)) =
      ∫ q : Torus, d.value q
    simpa only [zero_add] using h.symm
  exact h'.trans d.normalized

theorem lift_zero_outside {ω : Set Torus} (d : Data ω) (p : Plane)
    (hp : toTorus p ∉ ω) : lift d p = 0 := by
  change d.value (toTorus p) = 0
  exact image_eq_zero_of_notMem_tsupport (fun h => hp (d.localized h))

theorem lift_tsupport_subset {ω : Set Torus} (d : Data ω) :
    tsupport (lift d) ⊆ toTorus ⁻¹' tsupport d.value := by
  apply closure_minimal _ (isClosed_closure.preimage toTorus_continuous)
  intro p hp
  exact subset_closure hp

end FlowAnalysis.NormalizedLocalizedBump
