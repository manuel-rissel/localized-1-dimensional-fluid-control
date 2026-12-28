module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.LocalUniversality
public import FlowAnalysis.Periodization
public import FlowAnalysis.TorusReal

@[expose] public section

/-!
# Actual torus forcing obtained from local vector tests

The unit-period lattice sum of each actual compact smooth test is proved to
descend continuously through the two circle quotients. The descended real
components form a continuous complex vector field, which is then placed in
the genuine torus L² space and projected by the actual Leray operator.
Every map in this construction is proved real linear. Local universality is
therefore instantiated for this concrete forcing map, without any assumed
quotient descent, smoothness, linearity or dual representation.
-/

noncomputable section

namespace FlowAnalysis.LocalTorusForcing

open Set MeasureTheory KillingRigidity DistributionAffine2D DistributionVortex
open TorusFourier FourierLeray
open scoped Topology ENNReal ComplexConjugate

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

abbrev Plane := ℝ × ℝ

/-- The actual coordinate quotient map to `(ℝ/ℤ)²`. -/
def toTorus (p : Plane) : Torus := ![(p.1 : UnitAddCircle), (p.2 : UnitAddCircle)]

theorem toTorus_continuous : Continuous toTorus := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact (AddCircle.continuous_mk' (1 : ℝ)).comp continuous_fst
  · exact (AddCircle.continuous_mk' (1 : ℝ)).comp continuous_snd

theorem intCast_unitAddCircle_eq_zero (n : ℤ) : ((n : ℝ) : UnitAddCircle) = 0 := by
  have h : (n : ℝ) = n • (1 : ℝ) := by simp
  rw [h, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero]

theorem toTorus_shift (p : Plane) (n : Periodization.Lattice) :
    toTorus (p + Periodization.shift 1 n) = toTorus p := by
  ext i
  fin_cases i
  · change ((p.1 + 1 * (n.1 : ℝ) : ℝ) : UnitAddCircle) = (p.1 : UnitAddCircle)
    rw [one_mul, AddCircle.coe_add, intCast_unitAddCircle_eq_zero, add_zero]
  · change ((p.2 + 1 * (n.2 : ℝ) : ℝ) : UnitAddCircle) = (p.2 : UnitAddCircle)
    rw [one_mul, AddCircle.coe_add, intCast_unitAddCircle_eq_zero, add_zero]

theorem toTorus_surjective : Function.Surjective toTorus := by
  intro q
  obtain ⟨x, hx⟩ := QuotientAddGroup.mk_surjective (q 0)
  obtain ⟨y, hy⟩ := QuotientAddGroup.mk_surjective (q 1)
  refine ⟨(x, y), ?_⟩
  ext i
  fin_cases i
  · exact hx
  · exact hy

def liftPeriodicSecond (g : Plane → ℝ)
    (hy : ∀ x, Function.Periodic (fun y => g (x, y)) 1)
    (x : ℝ) (y : UnitAddCircle) : ℝ := (hy x).lift y

theorem liftPeriodicSecond_periodic (g : Plane → ℝ)
    (hx : ∀ y, Function.Periodic (fun x => g (x, y)) 1)
    (hy : ∀ x, Function.Periodic (fun y => g (x, y)) 1) (y : UnitAddCircle) :
    Function.Periodic (fun x => liftPeriodicSecond g hy x y) 1 := by
  intro x
  refine QuotientAddGroup.induction_on y ?_
  intro t
  exact hx t x

def liftDoublePeriodic (g : Plane → ℝ)
    (hx : ∀ y, Function.Periodic (fun x => g (x, y)) 1)
    (hy : ∀ x, Function.Periodic (fun y => g (x, y)) 1)
    (q : UnitAddCircle × UnitAddCircle) : ℝ :=
  (liftPeriodicSecond_periodic g hx hy q.2).lift q.1

@[simp] theorem liftDoublePeriodic_coe (g : Plane → ℝ)
    (hx : ∀ y, Function.Periodic (fun x => g (x, y)) 1)
    (hy : ∀ x, Function.Periodic (fun y => g (x, y)) 1) (x y : ℝ) :
    liftDoublePeriodic g hx hy ((x : UnitAddCircle), (y : UnitAddCircle)) = g (x, y) := rfl

/-- Continuity descends by the genuine product open quotient map. -/
theorem continuous_liftDoublePeriodic {g : Plane → ℝ} (hg : Continuous g)
    (hx : ∀ y, Function.Periodic (fun x => g (x, y)) 1)
    (hy : ∀ x, Function.Periodic (fun y => g (x, y)) 1) :
    Continuous (liftDoublePeriodic g hx hy) := by
  have hq : IsOpenQuotientMap
      (Prod.map ((↑) : ℝ → UnitAddCircle) ((↑) : ℝ → UnitAddCircle)) :=
    (QuotientAddGroup.isOpenQuotientMap_mk (N := AddSubgroup.zmultiples (1 : ℝ))).prodMap
      (QuotientAddGroup.isOpenQuotientMap_mk (N := AddSubgroup.zmultiples (1 : ℝ)))
  apply hq.continuous_comp_iff.mp
  exact hg

def descendPeriodic (g : Plane → ℝ)
    (hx : ∀ y, Function.Periodic (fun x => g (x, y)) 1)
    (hy : ∀ x, Function.Periodic (fun y => g (x, y)) 1) (hg : Continuous g) : C(Torus, ℝ) :=
  ⟨fun q => liftDoublePeriodic g hx hy (q 0, q 1),
    (continuous_liftDoublePeriodic hg hx hy).comp
      ((continuous_apply 0).prodMk (continuous_apply 1))⟩

@[simp] theorem descendPeriodic_toTorus (g : Plane → ℝ)
    (hx : ∀ y, Function.Periodic (fun x => g (x, y)) 1)
    (hy : ∀ x, Function.Periodic (fun y => g (x, y)) 1) (hg : Continuous g) (p : Plane) :
    descendPeriodic g hx hy hg (toTorus p) = g p := rfl

theorem periodize_unit_periodic_first (f : Plane → ℝ) (y : ℝ) :
    Function.Periodic (fun x => Periodization.periodize 1 f (x, y)) 1 := by
  intro x
  simpa [Periodization.shift] using Periodization.periodize_shift 1 f (x, y) (1, 0)

theorem periodize_unit_periodic_second (f : Plane → ℝ) (x : ℝ) :
    Function.Periodic (fun y => Periodization.periodize 1 f (x, y)) 1 := by
  intro y
  simpa [Periodization.shift] using Periodization.periodize_shift 1 f (x, y) (0, 1)

/-- A genuine local scalar test, actually periodized and descended to the torus. -/
def periodizedTest (O : Set Plane) (φ : localTests O) : C(Torus, ℝ) :=
  descendPeriodic (Periodization.periodize 1 (φ : SchwartzMap Plane ℝ))
    (periodize_unit_periodic_first _) (periodize_unit_periodic_second _)
    (Periodization.contDiff_periodize (by norm_num) φ.property.1
      ((φ : SchwartzMap Plane ℝ).smooth ⊤)).continuous

@[simp] theorem periodizedTest_toTorus (O : Set Plane) (φ : localTests O) (p : Plane) :
    periodizedTest O φ (toTorus p) = Periodization.periodize 1 (φ : SchwartzMap Plane ℝ) p := rfl

/-- The support of the descended scalar test lies in the actual quotient
image of its original compact support. -/
theorem periodizedTest_tsupport_subset (O : Set Plane) (φ : localTests O) :
    tsupport (periodizedTest O φ) ⊆ toTorus '' tsupport (φ : SchwartzMap Plane ℝ) := by
  apply closure_minimal _ (φ.property.1.image toTorus_continuous).isClosed
  intro q hq
  by_contra hn
  obtain ⟨p, rfl⟩ := toTorus_surjective q
  have hzero : ∀ n : Periodization.Lattice,
      (φ : SchwartzMap Plane ℝ) (p + Periodization.shift 1 n) = 0 := by
    intro n
    by_contra hnonzero
    exact hn ⟨p + Periodization.shift 1 n, subset_tsupport _ hnonzero, toTorus_shift p n⟩
  apply hq
  change (∑ᶠ n : Periodization.Lattice, (φ : SchwartzMap Plane ℝ) (p + Periodization.shift 1 n)) = 0
  simp only [hzero, finsum_zero]

theorem periodizedTest_tsupport_subset_control (O : Set Plane) (φ : localTests O) :
    tsupport (periodizedTest O φ) ⊆ toTorus '' O :=
  (periodizedTest_tsupport_subset O φ).trans (image_mono φ.property.2)

theorem periodizedTest_add (O : Set Plane) (φ ψ : localTests O) :
    periodizedTest O (φ + ψ) = periodizedTest O φ + periodizedTest O ψ := by
  ext q
  obtain ⟨p, rfl⟩ := toTorus_surjective q
  simp only [ContinuousMap.add_apply, periodizedTest_toTorus]
  exact congrFun (Periodization.periodize_add (by norm_num) φ.property.1 ψ.property.1) p

theorem periodizedTest_smul (O : Set Plane) (c : ℝ) (φ : localTests O) :
    periodizedTest O (c • φ) = c • periodizedTest O φ := by
  ext q
  obtain ⟨p, rfl⟩ := toTorus_surjective q
  simp only [ContinuousMap.smul_apply, periodizedTest_toTorus]
  exact congrFun (Periodization.periodize_smul_const 1 (φ : SchwartzMap Plane ℝ) c) p

/-- Real linearity is derived from finite lattice sums and quotient descent. -/
def periodizedTestLinearMap (O : Set Plane) : localTests O →ₗ[ℝ] C(Torus, ℝ) where
  toFun := periodizedTest O
  map_add' := periodizedTest_add O
  map_smul' c φ := periodizedTest_smul O c φ

/-- The actual continuous vector field with real periodized components,
written in the complex coordinates used by Fourier series. -/
def continuousVector (O : Set Plane) (v : VectorTests O) : C(Torus, Coefficient) where
  toFun q := WithLp.toLp 2 ![(periodizedTest O v.1 q : ℂ), (periodizedTest O v.2 q : ℂ)]
  continuous_toFun := by
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℂ)).comp
    apply continuous_pi
    intro i
    fin_cases i
    · exact Complex.continuous_ofReal.comp (periodizedTest O v.1).continuous
    · exact Complex.continuous_ofReal.comp (periodizedTest O v.2).continuous

@[simp] theorem continuousVector_zero_apply (O : Set Plane) (v : VectorTests O) (q : Torus) :
    continuousVector O v q 0 = (periodizedTest O v.1 q : ℂ) := rfl

@[simp] theorem continuousVector_one_apply (O : Set Plane) (v : VectorTests O) (q : Torus) :
    continuousVector O v q 1 = (periodizedTest O v.2 q : ℂ) := rfl

/-- Pulling the descended vector field back to the plane returns the two
actual lattice sums, at every point, not merely almost everywhere. -/
theorem continuousVector_toTorus (O : Set Plane) (v : VectorTests O) (p : Plane) :
    continuousVector O v (toTorus p) = WithLp.toLp 2
      ![(Periodization.periodize 1 (v.1 : SchwartzMap Plane ℝ) p : ℂ),
        (Periodization.periodize 1 (v.2 : SchwartzMap Plane ℝ) p : ℂ)] := rfl

/-- The unprojected body force remains localized in the quotient image of
the control set. The later Leray projection is a separate operation. -/
theorem continuousVector_tsupport_subset_control (O : Set Plane) (v : VectorTests O) :
    tsupport (continuousVector O v) ⊆ toTorus '' O := by
  apply Subset.trans _ (union_subset (periodizedTest_tsupport_subset_control O v.1)
    (periodizedTest_tsupport_subset_control O v.2))
  apply closure_minimal _ ((isClosed_tsupport _).union (isClosed_tsupport _))
  intro q hq
  by_cases h₀ : periodizedTest O v.1 q = 0
  · right
    apply subset_tsupport _
    intro h₁
    apply hq
    apply PiLp.ext
    intro i
    fin_cases i
    · change (periodizedTest O v.1 q : ℂ) = 0
      rw [h₀, Complex.ofReal_zero]
    · change (periodizedTest O v.2 q : ℂ) = 0
      rw [h₁, Complex.ofReal_zero]
  · exact Or.inl (subset_tsupport _ h₀)

theorem continuousVector_add (O : Set Plane) (v w : VectorTests O) :
    continuousVector O (v + w) = continuousVector O v + continuousVector O w := by
  ext q i
  fin_cases i
  · change (periodizedTest O (v.1 + w.1) q : ℂ) =
      (periodizedTest O v.1 q : ℂ) + (periodizedTest O w.1 q : ℂ)
    rw [periodizedTest_add]
    simp
  · change (periodizedTest O (v.2 + w.2) q : ℂ) =
      (periodizedTest O v.2 q : ℂ) + (periodizedTest O w.2 q : ℂ)
    rw [periodizedTest_add]
    simp

theorem continuousVector_smul (O : Set Plane) (c : ℝ) (v : VectorTests O) :
    continuousVector O (c • v) = c • continuousVector O v := by
  ext q i
  fin_cases i
  · change (periodizedTest O (c • v.1) q : ℂ) = c • (periodizedTest O v.1 q : ℂ)
    rw [periodizedTest_smul]
    simp [Complex.real_smul]
  · change (periodizedTest O (c • v.2) q : ℂ) = c • (periodizedTest O v.2 q : ℂ)
    rw [periodizedTest_smul]
    simp [Complex.real_smul]

def continuousVectorLinearMap (O : Set Plane) : VectorTests O →ₗ[ℝ] C(Torus, Coefficient) where
  toFun := continuousVector O
  map_add' := continuousVector_add O
  map_smul' c v := continuousVector_smul O c v

theorem ofContinuous_add (f g : C(Torus, Coefficient)) :
    ofContinuous (f + g) = ofContinuous f + ofContinuous g := by
  apply PiLp.ext
  intro i
  change ofContinuous (f + g) i = ofContinuous f i + ofContinuous g i
  apply Lp.ext
  filter_upwards [ofContinuous_component_ae (f + g) i, ofContinuous_component_ae f i,
    ofContinuous_component_ae g i, Lp.coeFn_add (ofContinuous f i) (ofContinuous g i)]
    with q hfg hf hg hadd
  rw [hfg, hadd]
  change f q i + g q i = ofContinuous f i q + ofContinuous g i q
  rw [hf, hg]

theorem ofContinuous_real_smul (c : ℝ) (f : C(Torus, Coefficient)) :
    ofContinuous (c • f) = c • ofContinuous f := by
  apply PiLp.ext
  intro i
  change ofContinuous (c • f) i = c • ofContinuous f i
  apply Lp.ext
  filter_upwards [ofContinuous_component_ae (c • f) i,
    ofContinuous_component_ae f i, Lp.coeFn_smul c (ofContinuous f i)] with q hcf hf hsmul
  rw [hcf, hsmul]
  change c • f q i = c • ofContinuous f i q
  rw [hf]

/-- The genuine continuous-field-to-L² inclusion, bundled as real linear. -/
def ofContinuousLinearMap : C(Torus, Coefficient) →ₗ[ℝ] TorusL2 where
  toFun := ofContinuous
  map_add' := ofContinuous_add
  map_smul' c f := ofContinuous_real_smul c f

def unprojectedForcing (O : Set Plane) : VectorTests O →ₗ[ℝ] TorusL2 :=
  ofContinuousLinearMap.comp (continuousVectorLinearMap O)

/-- The concrete local force map: periodize, descend, embed into actual L²,
then apply the actual full-mean Leray projection. -/
def forcing (O : Set Plane) : VectorTests O →ₗ[ℝ] TorusL2 :=
  (leray.restrictScalars ℝ).toLinearMap.comp (unprojectedForcing O)

@[simp] theorem forcing_apply (O : Set Plane) (v : VectorTests O) :
    forcing O v = leray (ofContinuous (continuousVector O v)) := rfl

theorem continuousVector_real (O : Set Plane) (v : VectorTests O) (q : Torus) (i : Fin 2) :
    conj (continuousVector O v q i) = continuousVector O v q i := by
  fin_cases i
  · exact Complex.conj_ofReal _
  · exact Complex.conj_ofReal _

/-- The resulting force has actual real values almost everywhere on the torus. -/
theorem forcing_real (O : Set Plane) (v : VectorTests O) : TorusReal.IsReal (forcing O v) :=
  TorusReal.leray_ofContinuous_isReal (continuousVector O v) (continuousVector_real O v)

/-- The actual force satisfies the proved Fourier characterization of the
Leray range. This statement does not substitute for a spatial divergence lemma. -/
theorem forcing_spectral_divergence (O : Set Plane) (v : VectorTests O) (k : Frequency) :
    frequencyDivergence k (fourier (forcing O v) k) = 0 :=
  leray_divergence (ofContinuous (continuousVector O v)) k

theorem forcing_fourier (O : Set Plane) (v : VectorTests O) (k : Frequency) :
    fourier (forcing O v) k = multiplier k (WithLp.toLp 2
      (fun i : Fin 2 => ∫ q : Torus, UnitAddTorus.mFourier (-k) q * continuousVector O v q i)) := by
  rw [forcing_apply, leray_coefficient]
  congr 1
  ext i
  exact ofContinuous_fourier (continuousVector O v) k i

/-- Local universality for the concrete actual-torus forcing map. All
periodization, quotient and L² maps appearing here were constructed above. -/
theorem projected_zero_mean_test_mem {O : Set Plane} {R : ℝ}
    (hO : IsOpen O) (hconn : IsPreconnected O) (hR : 0 < R)
    (hs : tsupport (Cutoff.smallW R) ⊆ O)
    (M : Submodule ℝ TorusL2) (hM : IsClosed (M : Set TorusL2))
    (hXX : ∀ φ, forcing O (stressXX O φ) ∈ M)
    (hYY : ∀ φ, forcing O (stressYY O φ) ∈ M)
    (hXY : ∀ φ, forcing O (stressXY O φ) ∈ M)
    (hW : forcing O (seedVortexTest R hR hs) ∈ M)
    (v : VectorTests O) (hv₀ : integralFunctional O v.1 = 0)
    (hv₁ : integralFunctional O v.2 = 0) : forcing O v ∈ M :=
  LocalUniversality.zero_mean_image_mem hO hconn hR hs (forcing O) M hM hXX hYY hXY hW v hv₀ hv₁

/-- The concrete generator closure is the closure of the actual projected,
periodized images of all zero-mean local vector tests. -/
theorem generated_projected_space_eq {O : Set Plane} {R : ℝ}
    (hO : IsOpen O) (hconn : IsPreconnected O) (hR : 0 < R)
    (hs : tsupport (Cutoff.smallW R) ⊆ O) :
    LocalUniversality.generatedClosedSubmodule (forcing O) R hR hs =
      (Submodule.map (forcing O) (LocalUniversality.zeroMeanSubmodule O)).topologicalClosure :=
  LocalUniversality.generatedClosedSubmodule_eq_zeroMean_image_closure hO hconn hR hs (forcing O)

end FlowAnalysis.LocalTorusForcing
