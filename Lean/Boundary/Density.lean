module

public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Smooth test vorticities

Work on the ambient plane with Lebesgue measure restricted to the fluid region.
We first recover the unique smooth, compactly supported representative of a test
vorticity. Density follows by testing an element of the orthogonal complement
against those functions and applying the fundamental lemma of the calculus of
variations. No regularity of the boundary is needed.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set
open scoped ContDiff InnerProductSpace

namespace LocalizedBoundary

/-- Scalar vorticities on the fluid region, modulo almost everywhere equality. -/
abbrev Vorticity (Ω : Set (ℝ × ℝ)) := Lp ℝ 2 (volume.restrict Ω)

variable {Ω : Set (ℝ × ℝ)}

/-- A smooth representative with compact support contained in the fluid region. -/
def Represents (u : Vorticity Ω) (w : ℝ × ℝ → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) w ∧ HasCompactSupport w ∧ tsupport w ⊆ Ω ∧
    w =ᵐ[volume.restrict Ω] ⇑u

namespace Represents

variable {u v : Vorticity Ω} {f g : ℝ × ℝ → ℝ}

theorem add (hf : Represents u f) (hg : Represents v g) : Represents (u + v) (f + g) :=
  ⟨hf.1.add hg.1, hf.2.1.add hg.2.1,
    (tsupport_add f g).trans (union_subset hf.2.2.1 hg.2.2.1),
    (hf.2.2.2.add hg.2.2.2).trans (Lp.coeFn_add u v).symm⟩

theorem smul (c : ℝ) (hf : Represents u f) : Represents (c • u) (c • f) := by
  refine ⟨hf.1.const_smul c, hf.2.1.smul_left (f := fun _ ↦ c),
    (tsupport_smul_subset_right (fun _ ↦ c) f).trans hf.2.2.1, ?_⟩
  apply EventuallyEq.trans _ (Lp.coeFn_smul c u).symm
  filter_upwards [hf.2.2.2] with x hx using congrArg (c • ·) hx

/-- The support condition upgrades equality on the region to equality on the plane. -/
theorem unique (hf : Represents u f) (hg : Represents u g) : f = g := by
  refine Measure.eq_of_ae_eq (μ := volume) ?_ hf.1.continuous hg.1.continuous
  filter_upwards [ae_imp_of_ae_restrict (hf.2.2.2.trans hg.2.2.2.symm)] with x hx
  by_cases h : x ∈ Ω
  · exact hx h
  · rw [image_eq_zero_of_notMem_tsupport (mt (@hf.2.2.1 x) h),
        image_eq_zero_of_notMem_tsupport (mt (@hg.2.2.1 x) h)]

end Represents

/-- The subspace of test vorticities, with the induced L² norm. -/
def TestSpace (Ω : Set (ℝ × ℝ)) : Submodule ℝ (Vorticity Ω) where
  carrier := {u | ∃ w, Represents u w}
  zero_mem' := ⟨0, contDiff_const, HasCompactSupport.zero, by simp, (Lp.coeFn_zero _ _ _).symm⟩
  add_mem' := by
    rintro u v ⟨f, hf⟩ ⟨g, hg⟩
    exact ⟨f + g, hf.add hg⟩
  smul_mem' := by
    rintro c u ⟨f, hf⟩
    exact ⟨c • f, hf.smul c⟩

theorem mem_testSpace_iff (u : Vorticity Ω) :
    u ∈ TestSpace Ω ↔ ∃ w : ℝ × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) w ∧
      HasCompactSupport w ∧ tsupport w ⊆ Ω ∧ w =ᵐ[volume.restrict Ω] ⇑u :=
  Iff.rfl

theorem TestSpace.exists_representative (u : TestSpace Ω) : ∃ f, Represents u.val f :=
  u.property

open TestSpace in
/-- Recover the smooth test function. Uniqueness makes this assignment linear. -/
def representative (Ω : Set (ℝ × ℝ)) : TestSpace Ω →ₗ[ℝ] (ℝ × ℝ → ℝ) where
  toFun u := (exists_representative u).choose
  map_add' u v := (exists_representative (u + v)).choose_spec.unique
    ((exists_representative u).choose_spec.add (exists_representative v).choose_spec)
  map_smul' c u := (exists_representative (c • u)).choose_spec.unique
    ((exists_representative u).choose_spec.smul c)

theorem representative_represents (u : TestSpace Ω) : Represents u.val (representative Ω u) :=
  (TestSpace.exists_representative u).choose_spec

theorem representative_spec (_hΩ : IsOpen Ω) (u : TestSpace Ω) :
    ContDiff ℝ (⊤ : ℕ∞) (representative Ω u) ∧ HasCompactSupport (representative Ω u) ∧
      tsupport (representative Ω u) ⊆ Ω ∧
      representative Ω u =ᵐ[volume.restrict Ω] ⇑u.val :=
  representative_represents u

theorem representative_injective (Ω : Set (ℝ × ℝ)) : Function.Injective (representative Ω) := by
  intro u v h
  apply Subtype.ext
  apply Lp.ext
  have hu := (representative_represents u).2.2.2
  rw [h] at hu
  exact hu.symm.trans (representative_represents v).2.2.2

/-- An L² function orthogonal to all tests is zero as a distribution, hence a.e. -/
theorem testSpace_orthogonal_eq_bot (hΩ : IsOpen Ω) : (TestSpace Ω)ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro u hu
  have hloc := ((Lp.memLp u).locallyIntegrable (by norm_num)).locallyIntegrableOn Ω
  have hzero : ∀ᵐ x ∂volume.restrict Ω, x ∈ Ω → u x = 0 := by
    apply hΩ.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc
    intro f hf hc hs
    have hf₂ : MemLp f 2 (volume.restrict Ω) := hf.continuous.memLp_of_hasCompactSupport hc
    have hmem : hf₂.toLp f ∈ TestSpace Ω := ⟨f, hf, hc, hs, hf₂.coeFn_toLp.symm⟩
    have h := Submodule.inner_right_of_mem_orthogonal hmem hu
    rw [L2.inner_def] at h
    refine Eq.trans (integral_congr_ae ?_) h
    filter_upwards [hf₂.coeFn_toLp] with x hx
    rw [Real.inner_apply, hx, smul_eq_mul]
  apply Lp.ext
  filter_upwards [hzero, ae_restrict_mem hΩ.measurableSet,
    Lp.coeFn_zero ℝ 2 (volume.restrict Ω)] with x hx hmem hz using (hx hmem).trans hz.symm

/-- Smooth compactly supported vorticities are dense in L² on every open region. -/
theorem testSpace_dense (hΩ : IsOpen Ω) : DenseRange (TestSpace Ω).subtypeL := by
  change Dense (Set.range (Subtype.val : (↑(TestSpace Ω) : Set (Vorticity Ω)) → Vorticity Ω))
  rw [Subtype.range_coe, Submodule.dense_iff_topologicalClosure_eq_top,
    Submodule.topologicalClosure_eq_top_iff]
  exact testSpace_orthogonal_eq_bot hΩ

/-- The real L² pairing with a smooth, compactly supported test function. -/
def testFunctional (Ω : Set (ℝ × ℝ)) (φ : TestSpace Ω) : Vorticity Ω →L[ℝ] ℝ :=
  InnerProductSpace.toDual ℝ (Vorticity Ω) φ.val

/-- Riesz representation transports density of the tests to norm density in the dual. -/
theorem testFunctional_dense (hΩ : IsOpen Ω) : DenseRange (testFunctional Ω) :=
  (InnerProductSpace.toDual ℝ (Vorticity Ω)).surjective.denseRange.comp
    (testSpace_dense hΩ) (InnerProductSpace.toDual ℝ (Vorticity Ω)).continuous

private theorem testProduct_ae (φ w : TestSpace Ω) :
    (fun x ↦ ⟪φ.val x, w.val x⟫_ℝ) =ᵐ[volume.restrict Ω]
      (fun x ↦ representative Ω w x * representative Ω φ x) := by
  filter_upwards [(representative_represents φ).2.2.2,
    (representative_represents w).2.2.2] with x hφ hw
  rw [Real.inner_apply, hφ, hw, mul_comm]

theorem testProduct_integrable (φ w : TestSpace Ω) :
    IntegrableOn (fun x ↦ representative Ω w x * representative Ω φ x) Ω :=
  (L2.integrable_inner (𝕜 := ℝ) φ.val w.val).congr (testProduct_ae φ w)

/-- Evaluation on a test vorticity is the ordinary integral of the smooth representatives. -/
theorem testFunctional_apply (φ w : TestSpace Ω) :
    testFunctional Ω φ w.val = ∫ x in Ω, representative Ω w x * representative Ω φ x := by
  rw [testFunctional, InnerProductSpace.toDual_apply_apply, L2.inner_def]
  exact integral_congr_ae (testProduct_ae φ w)

end LocalizedBoundary
