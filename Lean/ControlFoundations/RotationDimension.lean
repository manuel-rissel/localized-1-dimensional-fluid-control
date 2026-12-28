module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.RotationEquations
public import ControlFoundations.RotationDistances

/-!
# Independence of the two summands of the actuator

At a point just above the medium center, F has nonzero horizontal
component and zero vertical component. The outer field A has vertical
component a at that point. In particular their sum is nonzero.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.RotationDimension

open Set FlowAnalysis RealSmoothSobolev RotationCores RotationPlane RotationDistances
open RigidCore Profiles
abbrev Plane := ℝ × ℝ

theorem profile_values {a : ℝ} (ha : 0 < a) (hsmall : a < 1/10) :
    (profile ha 0 : Plane → Plane) (a,a/100) = (-(a/100),a) ∧
    (profile ha 1 : Plane → Plane) (a,a/100) = (-(a/100),0) := by
  let p : Plane := (a,a/100)
  let c := Profiles.anchor a
  let d := Profiles.seedCenter a
  have hc : ‖E c‖ = a := by simpa only [CircularReduction.anchor_zero] using norm_anchor ha 0
  have hd : ‖E d‖ = a := by simpa only [CircularReduction.center_zero] using norm_center ha 0
  have hcd : a/3 < ‖E (c-d)‖ := by
    simpa only [CircularReduction.center_zero,CircularReduction.anchor_zero] using
      anchor_center_dist ha 0
  have hp : ‖E (p-c)‖ = a/100 := by
    have hs : ‖E (p-c)‖^2 = (a/100)^2 := by
      simp [norm_E_sq, p,c,Profiles.anchor]
    nlinarith [norm_nonneg (E (p-c))]
  have h₀ := outerField_germ (show 0 < a/2 by positivity) (by linarith) 0 p
    (by rw [sub_zero]; linarith [triangle_zero p c])
  have h₁ := large_germ (show 0 < a/50 by positivity) (by linarith) c p (by linarith)
  have hpc : ‖E p‖ < 2*a := by linarith [triangle_zero p c]
  rw [rev] at hp
  have h₃ := seed_vanish ha hsmall (show 0 < a/1000 by positivity) (by linarith)
    d p hd hpc (by linarith [triangle c p d])
  constructor
  · change (outerField (show 0 < a/2 by positivity) 0 : Plane → Plane) p = _
    rw [h₀.eq_of_nhds]
    simp [rotationField,p]
  · change (RotationEquations.moving ha c d : Plane → Plane) p = _
    simp only [RotationEquations.moving,composite,Submodule.coe_add,
      Pi.add_apply,h₁.eq_of_nhds,h₃.eq_of_nhds,add_zero]
    simp [rotationField,p,c,Profiles.anchor]

theorem profile_independent {a : ℝ} (ha : 0 < a) (hsmall : a < 1/10) :
    LinearIndependent ℝ (profile ha) := by
  obtain ⟨h₀,h₁⟩ := profile_values ha hsmall
  apply linearIndependent_fin2.mpr
  constructor
  · intro h
    rw [h] at h₁
    have hz := congrArg Prod.fst h₁
    change (0 : ℝ) = -(a/100) at hz
    linarith
  · intro b h
    rw [← h] at h₀
    change b • (profile ha 1 : Plane → Plane) (a,a/100) = _ at h₀
    rw [h₁] at h₀
    have hz := congrArg Prod.snd h₀
    change b * 0 = a at hz
    linarith

/-- The span has dimension exactly two. This does not assert minimality
among all possible localized control systems. -/
theorem dimension {a : ℝ} (ha : 0 < a) (hsmall : a < 1/10) :
    Module.finrank ℝ (controlSpace ha) = 2 := by
  exact (finrank_span_eq_card (profile_independent ha hsmall)).trans (Fintype.card_fin 2)

end ControlFoundations.RotationDimension
