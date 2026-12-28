module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.RegularizingFreeStability
public import FlowAnalysis.PhysicalEndpointExtension
public import FlowAnalysis.PhysicalSobolevLowering

@[expose] public section

/-!
# Endpoint maps of actual regularizing free curves

The initial phase is lowered without changing its underlying L2 class.
At positive times the endpoint is the actual smooth representative;
at zero it is the original phase. Genuine rough-flow L2 stability proves
L2 continuity of this map, independently of how the curves were selected.
-/

noncomputable section

namespace FlowAnalysis.RegularizingEndpointMap

open Set Filter TorusFourier TorusSobolev RealSmoothSobolev
open PhysicalEndpointExtension PhysicalSobolevLowering RoughPhysicalTrajectories
open RegularizingFreeStability
open scoped Topology NNReal

attribute [local irreducible] TorusSobolev.HasOrder

abbrev Plane := ℝ × ℝ

def lowerPhase (m : ℕ) (x : Phase (m : ℝ)) : Phase ((0 : ℕ) : ℝ) :=
  ⟨lowerNat 0 m (Nat.zero_le m) x.val, by
    simpa only [lowerNat_underlying] using x.property⟩

@[simp] theorem lowerPhase_coe (m : ℕ) (x : Phase (m : ℝ)) :
    (lowerPhase m x).val = lowerNat 0 m (Nat.zero_le m) x.val := rfl

@[simp] theorem lowerPhase_underlying (m : ℕ) (x : Phase (m : ℝ)) :
    (lowerPhase m x).val.val = x.val.val := lowerNat_underlying 0 m _ _

theorem lowerPhase_continuous (m : ℕ) : Continuous (lowerPhase m) :=
  ((lowerNat 0 m (Nat.zero_le m)).continuous.comp continuous_subtype_val).subtype_mk _

theorem lowerPhase_ofSmooth (m : ℕ) (v : SmoothField)
    (hv : ∀ p, PhysicalStress.divergence (v : Plane → Plane) p = 0) :
    lowerPhase m (PhysicalEndpointExtension.ofSmooth m v hv) =
      PhysicalEndpointExtension.ofSmooth 0 v hv := by
  apply Subtype.ext
  simp only [lowerPhase_coe, PhysicalEndpointExtension.ofSmooth_coe, lowerNat_realize]

variable {ν : ℝ} (F : ∀ x : Phase ((0 : ℕ) : ℝ), RegularizingFreeCurve ν x.val)

def endpoint (m : ℕ) (t : ℝ≥0) (x : Phase (m : ℝ)) : Phase (m : ℝ) :=
  if ht : 0 < (t : ℝ) then
    PhysicalEndpointExtension.ofSmooth m ((F (lowerPhase m x)).smoothState t)
      ((F (lowerPhase m x)).divergence t ht)
  else x

@[simp] theorem endpoint_zero (m : ℕ) (x : Phase (m : ℝ)) : endpoint F m 0 x = x := by
  exact dite_eq_right (by norm_num)

theorem endpoint_pos (m : ℕ) {t : ℝ≥0} (ht : 0 < (t : ℝ)) (x : Phase (m : ℝ)) :
    endpoint F m t x = PhysicalEndpointExtension.ofSmooth m
      ((F (lowerPhase m x)).smoothState t) ((F (lowerPhase m x)).divergence t ht) := dite_eq_left ht

/-- The higher-order endpoint is exactly the same actual L2 velocity. -/
theorem endpoint_underlying (m : ℕ) (t : ℝ≥0) (x : Phase (m : ℝ)) :
    (endpoint F m t x).val.val = ((F (lowerPhase m x)).state t).val := by
  by_cases ht : 0 < (t : ℝ)
  · rw [endpoint_pos F m ht, PhysicalEndpointExtension.ofSmooth_coe, realize_underlying]
    have h := congrArg Subtype.val ((F (lowerPhase m x)).smooth_matches t ht)
    rw [realize_underlying] at h
    exact h
  · have ht0 : (t : ℝ) = 0 := le_antisymm (le_of_not_gt ht) t.property
    have hzero : t = 0 := Subtype.ext ht0
    subst t
    rw [endpoint_zero, NNReal.coe_zero, (F (lowerPhase m x)).initial,
      lowerPhase_underlying]

theorem endpoint_L2_norm_le (hν : 0 < ν) (m : ℕ) (t : ℝ≥0)
    (x y : Phase (m : ℝ)) {R : ℝ} (hR : ‖y.val.val‖ ^ 2 ≤ R) :
    ‖(endpoint F m t x).val.val - (endpoint F m t y).val.val‖ ≤
      amplification ν R (t : ℝ) * ‖x.val.val - y.val.val‖ := by
  rw [endpoint_underlying, endpoint_underlying]
  have h := state_norm_le hν (F (lowerPhase m x)) (F (lowerPhase m y))
    (by simpa only [lowerPhase_underlying] using hR)
    (show (t : ℝ) ∈ Icc (0 : ℝ) (t : ℝ) from ⟨t.property, le_rfl⟩)
  simpa only [lowerPhase_underlying] using h

/-- At every nonnegative time, the endpoint depends continuously on its
initial phase in the actual L2 norm. -/
theorem endpoint_L2_continuousAt (hν : 0 < ν) (m : ℕ) (t : ℝ≥0) (x : Phase (m : ℝ)) :
    ContinuousAt (fun y => (endpoint F m t y).val.val) x := by
  have hi : Continuous (fun y : Phase (m : ℝ) => y.val.val) :=
    (TorusSobolev.inclusion (m : ℝ) (Nat.cast_nonneg m)).continuous.comp continuous_subtype_val
  have hz : Tendsto (fun y : Phase (m : ℝ) => ‖y.val.val - x.val.val‖) (𝓝 x) (𝓝 0) := by
    simpa only [sub_self, norm_zero] using ((hi.tendsto x).sub_const x.val.val).norm
  have hbound : Tendsto (fun y : Phase (m : ℝ) =>
      amplification ν (‖x.val.val‖ ^ 2) (t : ℝ) * ‖y.val.val - x.val.val‖) (𝓝 x) (𝓝 0) := by
    simpa only [mul_zero] using hz.const_mul (amplification ν (‖x.val.val‖ ^ 2) (t : ℝ))
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact squeeze_zero (fun _ => norm_nonneg _)
    (fun y => endpoint_L2_norm_le F hν m t y x le_rfl) hbound

theorem endpoint_compatible (D : SmoothFreeEvolution.Data ν) (m : ℕ)
    (hmatch : ∀ (v : SmoothField)
      (hv : ∀ p, PhysicalStress.divergence (v : Plane → Plane) p = 0),
      ∀ t, 0 < t → (F (PhysicalEndpointExtension.ofSmooth 0 v hv)).smoothState t = D.curve v t) :
    Compatible D m (endpoint F m) := by
  intro t v hv
  by_cases ht : 0 < (t : ℝ)
  · rw [endpoint_pos F m ht, PhysicalEndpointExtension.ofSmooth_coe,
      lowerPhase_ofSmooth, hmatch v hv t ht]
  · have ht0 : (t : ℝ) = 0 := le_antisymm (le_of_not_gt ht) t.property
    have hzero : t = 0 := Subtype.ext ht0
    subst t
    simp only [endpoint_zero, PhysicalEndpointExtension.ofSmooth_coe, NNReal.coe_zero, D.initial]

end FlowAnalysis.RegularizingEndpointMap
