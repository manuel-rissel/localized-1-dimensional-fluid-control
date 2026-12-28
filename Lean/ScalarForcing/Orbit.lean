module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Mathlib.Analysis.Real.Pi.Bounds
public import ScalarForcing.LoopLinear
public import ScalarForcing.Separation
public import ScalarForcing.TwoTurns
public import ScalarForcing.Arc
public import ControlFoundations.ForcedGeometry

/-!
# Recovering the displaced copies in two rounds

At phase zero a full circuit separates the angular derivative from
the available direction. The same derivative can then be subtracted
from an insertion at a shifted phase. A first step gives the copy at
π/6. Starting there, the two admissible increments π/6 and π/6 + 1/100
give precisely the remaining two copies.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.ScalarForcing

open Set FlowAnalysis RealSmoothSobolev TorusSobolev PhysicalPhaseSpace
open PhysicalMean RotationEquations PhysicalTranslation ForcedGeometry
open PhysicalTranslatedControl

attribute [local irreducible] TorusSobolev.HasOrder
set_option maxHeartbeats 750000

variable {a : ℝ} {m : ℕ} {A : Submodule ℝ (Sobolev (m:ℝ))}

/-- An insertion rule on the concrete periodic orbit, in chart coordinates. -/
def Inserts (A : Submodule ℝ (Sobolev (m:ℝ))) (ha : 0 < a) : Prop :=
  ∀ θ s : ℝ, 0 ≤ s → s < 2*Real.pi → realize m (rotW ha θ) ∈ A →
    ∀ Z : ℝ → SmoothField,
    Coast.Homogeneous (2*Real.pi-s) (fun t => rotW ha (θ+(s+t))) Z →
    Z 0 = rotW ha θ → physicalMean (Z (2*Real.pi-s)) = 0 →
    realize m (Z (2*Real.pi-s)) ∈ A

theorem transport_insertion (ha : 0 < a) (hs : a < 1/10) (hi : Inserts A ha)
    (θ s : ℝ) (hs₀ : 0 ≤ s) (hs₁ : s < 2*Real.pi) (hw : realize m (rotW ha θ) ∈ A)
    (hsep : ∀ n t, mixed n (rotF ha (θ+s+t)) (rotF ha (θ+t)) = 0) :
    realize m (rotW ha (θ + (2*Real.pi-s))) + (2*Real.pi-s) • realize m (rotD ha θ) ∈ A := by
  rw [← map_smul,← map_add,← insertion_terminal]
  refine hi θ s hs₀ hs₁ hw (insertion ha θ s)
    ⟨fun t _ => insertion_solenoidal ha θ s t, ?_⟩
    (insertion_zero ha θ s) (insertion_mean_zero ha θ s _)
  intro n t _
  rw [← add_assoc]
  exact insertion_deriv ha hs n θ s t (hsep n t)

theorem tangent_mem (ha : 0 < a) (hs : a < 1/10) (hi : Inserts A ha)
    (θ : ℝ) (hw : realize m (rotW ha θ) ∈ A) :
    realize m (rotD ha θ) ∈ A := by
  have hp : 0 < 2*Real.pi := by positivity
  have h := transport_insertion ha hs hi θ 0 le_rfl hp hw
    (fun n t => by rw [add_zero]; exact rotF_diagonal ha hs n _)
  rw [sub_zero,rotW_periodic ha θ] at h
  have ht := A.sub_mem h hw
  rw [add_sub_cancel_left] at ht
  simpa only [inv_smul_smul₀ hp.ne'] using A.smul_mem (2*Real.pi)⁻¹ ht

theorem turn_gap_mem (ha : 0 < a) (hs : a < 1/10) (hi : Inserts A ha)
    (θ β : ℝ) (hw : realize m (rotW ha θ) ∈ A) (hb : 0 < β)
    (hb' : β < 2*Real.pi) (hg : AngularGap β) : realize m (rotW ha (θ+β)) ∈ A := by
  have hd := tangent_mem ha hs hi θ hw
  have hsep (n : ℕ) (t : ℝ) :
      mixed n (rotF ha (θ + (2*Real.pi-β) + t)) (rotF ha (θ+t)) = 0 := by
    have hx : mixed n (rotF ha (θ + (2*Real.pi-β) + t))
        (rotF ha (θ + (2*Real.pi-β) + t + β)) = 0 :=
      mixed_gap n ha hs _ _ hg
    rwa [show θ + (2*Real.pi-β) + t + β = θ+t+2*Real.pi by ring,rotF_periodic ha (θ+t)] at hx
  have he := transport_insertion ha hs hi θ (2*Real.pi-β) (by linarith) (by linarith) hw hsep
  rw [sub_sub_cancel] at he
  simpa only [add_sub_cancel_right] using A.sub_mem he (A.smul_mem β hd)

/-- The common reference at π/6 keeps both second steps separated.
Subtracting its copy of the outer field leaves the three differences. -/
theorem two_rounds (ha : 0 < a) (hs : a < 1/10)
    (h0 : realize m (rotW ha 0) ∈ A) (hi : Inserts A ha) :
    realize m (rotF ha 0 - rotF ha (Real.pi/6)) ∈ A ∧
    realize m (rotF ha (Real.pi/3) - rotF ha (Real.pi/6)) ∈ A ∧
    realize m (rotF ha (Real.pi/3 + 1/100) - rotF ha (Real.pi/6)) ∈ A := by
  have hπ := Real.pi_gt_three
  have hg : AngularGap (Real.pi/6) := by norm_num [AngularGap]
  have hg' : AngularGap (Real.pi/6 + 1/100) := by
    unfold AngularGap
    rw [Circle.exp_add,Circle.coe_mul,← mul_sub_one,norm_mul,Circle.norm_coe,one_mul]
    linarith [chord_bounds.2]
  have href := turn_gap_mem ha hs hi 0 (Real.pi/6) h0 (by linarith) (by linarith) hg
  rw [zero_add] at href
  have hp := turn_gap_mem ha hs hi _ (Real.pi/6) href (by linarith) (by linarith) hg
  have hq := turn_gap_mem ha hs hi _ (Real.pi/6 + 1/100) href (by linarith) (by linarith) hg'
  rw [show Real.pi/6 + Real.pi/6 = Real.pi/3 by ring] at hp
  rw [show Real.pi/6 + (Real.pi/6 + 1/100) = Real.pi/3 + 1/100 by ring] at hq
  have cancel (θ : ℝ) (hθ : realize m (rotW ha θ) ∈ A) :
      realize m (rotF ha θ - rotF ha (Real.pi/6)) ∈ A := by
    have h := A.sub_mem hθ href
    rwa [← map_sub,rotW,rotW,add_sub_add_left_eq_sub] at h
  exact ⟨cancel _ h0,cancel _ hp,cancel _ hq⟩

theorem translated_orbit (ha : 0 < a) (hs : a < 1/10)
    (z : ℝ × ℝ) (θ : ℝ) :
    Coast.Euler (2*Real.pi) (fun t => translate z (rotW ha (θ+t))) := by
  refine ⟨fun t _ => translated_solenoidal z (rotW_solenoidal ha _), ?_⟩
  intro n t _
  simpa only [map_neg,operator_realize,operator_selfConvection] using
    operator_hasDerivAt n z (rotW_shift_deriv ha hs n θ t)

theorem translate_homogeneous {h : ℝ} {Y Z : ℝ → SmoothField} (z : ℝ × ℝ)
    (hz : Coast.Homogeneous h Y Z) :
    Coast.Homogeneous h (fun t => translate z (Y t)) (fun t => translate z (Z t)) := by
  refine ⟨fun t ht => translated_solenoidal z (hz.sol t ht), ?_⟩
  intro n t ht
  simpa only [map_neg,operator_realize,operator_mixed] using
    operator_hasDerivAt n z (hz.deriv n t ht)

/-- Solvability of the affine equation along translated, reversed
Euler orbits, for every smooth solenoidal incoming datum. -/
def ReversedAffine (ν : ℝ) (z : ℝ × ℝ) (ha : 0 < a) : Prop :=
  ∀ θ : ℝ, ∀ u : SmoothField, u ∈ solenoidalFields →
    ∃ V : ℝ → SmoothField, Coast.Affine ν (2*Real.pi)
      (fun t => -translate z (rotW ha (θ+(2*Real.pi-t)))) V ∧ V 0 = u

end ControlFoundations.ScalarForcing
