module
public import SingleControl.WeakTorusFields
public import ControlFoundations.SmoothTargetReduction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Identification of the full test class and of the constant tests -/

@[expose] public noncomputable section
namespace SingleControl.WeakTorus
open Set Filter MeasureTheory FlowAnalysis ControlFoundations ControlFoundations.Registry
open ControlFoundations.PhysicalObservations RealSmoothSobolev
open PhysicalForcedReference EnergyApproximation PhysicalPhaseSpace
open scoped Topology ContDiff
attribute [local irreducible] TorusSobolev.HasOrder

theorem mem_iff (w : L2) :
    (∃ v : V1, v.val.val = w) ↔ MemHs 1 w ∧ Velocity w := by
  constructor
  · rintro ⟨v,rfl⟩
    exact ⟨SobolevNorm.memHs 1 v.val,v.property⟩
  · rintro ⟨hm,hv⟩
    obtain ⟨v,rfl⟩ := (SobolevNorm.memHs_iff 1 w).mp hm
    exact ⟨⟨v,hv⟩,rfl⟩

/-- Agreement on every smooth solenoidal quotient test, without choosing
a normalization of its mean. -/
theorem smooth_test (φ : C(Torus, Registry.Plane)) (hφ : IsSmooth φ)
    (hd : ∀ p, divergence (lift φ) p = 0) :
    ∃ v : V1, v.val.val = toL2 φ ∧ ∀ z : V1,
      curlPair z.val v.val = diffusion z.val.val φ ∧ stress z v = transport z.val.val φ := by
  obtain ⟨v,hv⟩ := (mem_iff _).mpr
    ⟨SmoothTargetReduction.smooth_memHs 1 hφ,SmoothTargetReduction.smooth_velocity hφ hd⟩
  let a := (PeriodGeometry.rescale period_pos).symm (WeakTest.spatial φ hφ)
  have ht : test a = φ := by
    change PeriodGeometry.quotient period_pos (PeriodGeometry.rescale period_pos a) = φ
    unfold a
    rw [LinearEquiv.apply_symm_apply,WeakTest.quotient_spatial]
  have ha : smooth a = v.val := by
    apply Subtype.ext
    rw [← smooth_l2,ht,hv]
  refine ⟨v,hv,fun z => ⟨?_,?_⟩⟩
  · rw [← ht,diffusion_eq _ z.property,ha]
  · rw [stress_eq _ _ a ha,ht]

/-- Constant tests are present and both spatial terms vanish identically. -/
theorem constant_test (c : Registry.Plane) :
    ∃ v : V1, v.val.val = toL2 (ContinuousMap.const Torus c) ∧
      ∀ z : V1, curlPair z.val v.val = 0 ∧ stress z v = 0 := by
  let φ := ContinuousMap.const Torus c
  have he : lift φ = fun _ => c := rfl
  have hφ : IsSmooth φ := by rw [IsSmooth,he]; exact contDiff_const
  have hd : ∀ p, divergence (lift φ) p = 0 := by simp [he,divergence]
  obtain ⟨v,hv,h⟩ := smooth_test φ hφ hd
  refine ⟨v,hv,fun z => ?_⟩
  rw [(h z).1,(h z).2]
  simp [diffusion,transport,he,negativeLaplacian,component]

end SingleControl.WeakTorus
