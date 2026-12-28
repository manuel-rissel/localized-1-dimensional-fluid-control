module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.DistributionVortex
public import FlowAnalysis.Separation

@[expose] public section

/-!
# Local universality from actual symmetric stresses and the seed vortex

Let `F` be any real linear map from genuine vector local tests into a real
normed space. If a closed subspace contains the `F`-images of the three
symmetric stress-divergence families and the actual seed vortex, it contains
the `F`-image of every zero-integral vector test.

The proof uses actual Hahn--Banach separation. A separating continuous
functional pulls back along `F` to an algebraic functional on genuine tests;
the proved stress-and-vortex annihilator theorem applies directly. No
continuity of `F`, test-function LF topology, representation of Sobolev
duals by distributions, or assumed density statement is needed.

The final theorem identifies the concrete closed generated subspace with
the closure of the image of the entire zero-mean test subspace.
-/

open Set MeasureTheory
open scoped Topology

namespace FlowAnalysis.LocalUniversality

open FlowAnalysis.KillingRigidity FlowAnalysis.DistributionAffine2D
open FlowAnalysis.DistributionVortex

abbrev Plane := ℝ × ℝ

/-- The actual two component integrals, as a linear map. -/
noncomputable def vectorIntegral (O : Set Plane) : VectorTests O →ₗ[ℝ] Plane :=
  (integralFunctional O).prodMap (integralFunctional O)

@[simp] theorem vectorIntegral_apply (O : Set Plane) (v : VectorTests O) :
    vectorIntegral O v = (integralFunctional O v.1, integralFunctional O v.2) := rfl

noncomputable def zeroMeanSubmodule (O : Set Plane) : Submodule ℝ (VectorTests O) :=
  LinearMap.ker (vectorIntegral O)

@[simp] theorem mem_zeroMeanSubmodule {O : Set Plane} (v : VectorTests O) :
    v ∈ zeroMeanSubmodule O ↔
      integralFunctional O v.1 = 0 ∧ integralFunctional O v.2 = 0 := by
  change (integralFunctional O v.1, integralFunctional O v.2) = (0 : Plane) ↔ _
  exact Prod.ext_iff

theorem mem_zeroMeanSubmodule_iff_integral_zero {O : Set Plane} (v : VectorTests O) :
    v ∈ zeroMeanSubmodule O ↔ (∫ p, vectorField v p) = 0 := by
  rw [mem_zeroMeanSubmodule, zero_integral_iff_component_integrals_zero]

/-- The concrete generating family in the genuine vector test space. -/
noncomputable def generators {O : Set Plane} (R : ℝ) (hR : 0 < R)
    (hs : tsupport (Cutoff.smallW R) ⊆ O) : Set (VectorTests O) :=
  insert (seedVortexTest R hR hs)
    (range (stressXX O) ∪ (range (stressYY O) ∪ range (stressXY O)))

theorem generators_mem_zeroMean {O : Set Plane} {R : ℝ} (hR : 0 < R)
    (hs : tsupport (Cutoff.smallW R) ⊆ O) :
    generators R hR hs ⊆ zeroMeanSubmodule O := by
  intro v hv
  change v = seedVortexTest R hR hs ∨
    v ∈ range (stressXX O) ∨ v ∈ range (stressYY O) ∨ v ∈ range (stressXY O) at hv
  apply (mem_zeroMeanSubmodule v).mpr
  rcases hv with rfl | ⟨φ, rfl⟩ | ⟨φ, rfl⟩ | ⟨φ, rfl⟩
  · exact seedVortexTest_component_integrals_zero R hR hs
  · exact stressXX_component_integrals_zero O φ
  · exact stressYY_component_integrals_zero O φ
  · exact stressXY_component_integrals_zero O φ

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Actual local zero-mean universality. The hypotheses are membership of
the concrete stress and vortex images in a closed subspace, not a dual
representation or density conclusion. The force map is explicitly linear. -/
theorem zero_mean_image_mem {O : Set Plane} {R : ℝ}
    (hO : IsOpen O) (hconn : IsPreconnected O) (hR : 0 < R)
    (hs : tsupport (Cutoff.smallW R) ⊆ O) (F : VectorTests O →ₗ[ℝ] X)
    (M : Submodule ℝ X) (hM : IsClosed (M : Set X))
    (hXX : ∀ φ, F (stressXX O φ) ∈ M)
    (hYY : ∀ φ, F (stressYY O φ) ∈ M)
    (hXY : ∀ φ, F (stressXY O φ) ∈ M)
    (hW : F (seedVortexTest R hR hs) ∈ M)
    (v : VectorTests O) (hv₀ : integralFunctional O v.1 = 0)
    (hv₁ : integralFunctional O v.2 = 0) : F v ∈ M := by
  apply (Separation.mem_iff_all_annihilators_vanish M hM (F v)).mpr
  intro ℓ hℓ
  let L : VectorTests O →ₗ[ℝ] ℝ := ℓ.toLinearMap.comp F
  exact annihilates_zero_mean_of_stress_and_vortex hO hconn hR hs L
    (fun φ => hℓ _ (hXX φ)) (fun φ => hℓ _ (hYY φ)) (fun φ => hℓ _ (hXY φ))
    (hℓ _ hW) v hv₀ hv₁

/-- Version stated with the actual vector Lebesgue integral. -/
theorem zero_integral_image_mem {O : Set Plane} {R : ℝ}
    (hO : IsOpen O) (hconn : IsPreconnected O) (hR : 0 < R)
    (hs : tsupport (Cutoff.smallW R) ⊆ O) (F : VectorTests O →ₗ[ℝ] X)
    (M : Submodule ℝ X) (hM : IsClosed (M : Set X))
    (hXX : ∀ φ, F (stressXX O φ) ∈ M)
    (hYY : ∀ φ, F (stressYY O φ) ∈ M)
    (hXY : ∀ φ, F (stressXY O φ) ∈ M)
    (hW : F (seedVortexTest R hR hs) ∈ M)
    (v : VectorTests O) (hv : (∫ p, vectorField v p) = 0) : F v ∈ M := by
  obtain ⟨hv₀, hv₁⟩ := (zero_integral_iff_component_integrals_zero v).mp hv
  exact zero_mean_image_mem hO hconn hR hs F M hM hXX hYY hXY hW v hv₀ hv₁

/-- A raw compact smooth vector force is first bundled by its actual
components. Its zero integral is exactly the momentum condition used above. -/
theorem smooth_zero_integral_image_mem {O : Set Plane} {R : ℝ}
    (hO : IsOpen O) (hconn : IsPreconnected O) (hR : 0 < R)
    (hs : tsupport (Cutoff.smallW R) ⊆ O) (F : VectorTests O →ₗ[ℝ] X)
    (M : Submodule ℝ X) (hM : IsClosed (M : Set X))
    (hXX : ∀ φ, F (stressXX O φ) ∈ M)
    (hYY : ∀ φ, F (stressYY O φ) ∈ M)
    (hXY : ∀ φ, F (stressXY O φ) ∈ M)
    (hW : F (seedVortexTest R hR hs) ∈ M)
    (f : Plane → Plane) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hc : HasCompactSupport f) (hfs : tsupport f ⊆ O) (hzero : (∫ p, f p) = 0) :
    F (vectorTestOfSmoothCompact hf hc hfs) ∈ M := by
  exact zero_integral_image_mem hO hconn hR hs F M hM hXX hYY hXY hW
    (vectorTestOfSmoothCompact hf hc hfs) (by simpa only [vectorField_vectorTestOfSmoothCompact] using hzero)

/-- The actual closed linear span of the concrete generator images. -/
noncomputable def generatedClosedSubmodule {O : Set Plane} (F : VectorTests O →ₗ[ℝ] X)
    (R : ℝ) (hR : 0 < R) (hs : tsupport (Cutoff.smallW R) ⊆ O) : Submodule ℝ X :=
  (Submodule.span ℝ (F '' generators R hR hs)).topologicalClosure

theorem generator_image_mem_generatedClosedSubmodule {O : Set Plane} {R : ℝ}
    (F : VectorTests O →ₗ[ℝ] X) (hR : 0 < R) (hs : tsupport (Cutoff.smallW R) ⊆ O)
    {v : VectorTests O} (hv : v ∈ generators R hR hs) :
    F v ∈ generatedClosedSubmodule F R hR hs :=
  (Submodule.span ℝ (F '' generators R hR hs)).le_topologicalClosure
    (Submodule.subset_span ⟨v, hv, rfl⟩)

/-- The generator images approximate the image of every zero-mean vector
test in the actual norm topology of `X`; this is proved, not assumed. -/
theorem zero_mean_image_mem_generated {O : Set Plane} {R : ℝ}
    (hO : IsOpen O) (hconn : IsPreconnected O) (hR : 0 < R)
    (hs : tsupport (Cutoff.smallW R) ⊆ O) (F : VectorTests O →ₗ[ℝ] X)
    (v : VectorTests O) (hv₀ : integralFunctional O v.1 = 0)
    (hv₁ : integralFunctional O v.2 = 0) :
    F v ∈ generatedClosedSubmodule F R hR hs := by
  apply zero_mean_image_mem hO hconn hR hs F (generatedClosedSubmodule F R hR hs)
    (Submodule.isClosed_topologicalClosure _) ?_ ?_ ?_ ?_ v hv₀ hv₁
  · intro φ
    exact generator_image_mem_generatedClosedSubmodule F hR hs
      (Or.inr (Or.inl ⟨φ, rfl⟩))
  · intro φ
    exact generator_image_mem_generatedClosedSubmodule F hR hs
      (Or.inr (Or.inr (Or.inl ⟨φ, rfl⟩)))
  · intro φ
    exact generator_image_mem_generatedClosedSubmodule F hR hs
      (Or.inr (Or.inr (Or.inr ⟨φ, rfl⟩)))
  · exact generator_image_mem_generatedClosedSubmodule F hR hs (Or.inl rfl)

/-- The concrete closed span equals the closure of the image of the entire
actual zero-mean test subspace. Both inclusions are proved from the generator
formulas, the vortex moments, connected rigidity, and Hahn--Banach. -/
theorem generatedClosedSubmodule_eq_zeroMean_image_closure {O : Set Plane} {R : ℝ}
    (hO : IsOpen O) (hconn : IsPreconnected O) (hR : 0 < R)
    (hs : tsupport (Cutoff.smallW R) ⊆ O) (F : VectorTests O →ₗ[ℝ] X) :
    generatedClosedSubmodule F R hR hs = (Submodule.map F (zeroMeanSubmodule O)).topologicalClosure := by
  apply le_antisymm
  · apply Submodule.topologicalClosure_mono
    apply Submodule.span_le.mpr
    rintro x ⟨v, hv, rfl⟩
    exact Submodule.mem_map.mpr ⟨v, generators_mem_zeroMean hR hs hv, rfl⟩
  · apply (Submodule.map F (zeroMeanSubmodule O)).topologicalClosure_minimal
      ?_ (Submodule.isClosed_topologicalClosure _)
    intro x hx
    obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.mp hx
    obtain ⟨hv₀, hv₁⟩ := (mem_zeroMeanSubmodule v).mp hv
    exact zero_mean_image_mem_generated hO hconn hR hs F v hv₀ hv₁

end FlowAnalysis.LocalUniversality
