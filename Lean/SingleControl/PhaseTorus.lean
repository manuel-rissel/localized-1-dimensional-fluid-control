module
public import SingleControl.PhaseTorusVariation

/-! # Transport of Euler phases on the torus with smooth time-dependent forcing -/

@[expose] public noncomputable section
namespace SingleControl.Phases.Periodic
open Set Filter MeasureTheory FlowAnalysis ControlFoundations Planar.FourierControl
open RealSmoothSobolev (SmoothField realize smooth periodic realize_injective)
open PhysicalPhaseSpace (solenoidalFields)
open PhysicalMean (physicalMean)
open TorusSobolev (Sobolev)
open ControlFoundations.RotationEquations (mixed mixed_add mixed_sub)
open ControlFoundations.ScalarForcing (mixed_scale)
open ControlFoundations.AdjointMean (average)
open Planar.TorusCriterion (subinterval backward_linear slope_zero B_deriv tangent)
open SingleControl.Energy.Torus
open CanonicalLinearizedProjection (Family)
open scoped Topology ContDiff
attribute [local irreducible] TorusSobolev.HasOrder
variable {m : ℕ} {A : Submodule ℝ (Sobolev (m:ℝ))} {F : Family}
  {Y Z W U D : ℝ → SmoothField} {v : SmoothField} {s S t a b : ℝ}
  {k : Energy.Forcing}

theorem variation_initial (D Y : ℝ → SmoothField) (s : ℝ) : variation D Y s s = Y s := by
  rw [variation,sub_self,zero_smul,add_zero]

theorem terminal_speed (hS : 0 < S) (hy : Path k S Y D)
    (ha : IsClosed (A : Set (Sobolev (m:ℝ)))) (hp : Preserves Y S A)
    (h₀ : realize m (Y 0) ∈ A) (h₁ : realize m (Y S) ∈ A)
    (hf : ∀ t ∈ Icc (0:ℝ) S, realize m (D t) ∈ A) :
    realize m (speed D Y S) ∈ A := by
  have he := endpoint (driven hy) hS hp (variation_contact hy 0 hf) ha
    (fun _ ht => variation_sol hy 0 ht)
    (by rw [variation_initial]; exact hy.mean _ (left_mem_Icc.mpr hS.le))
    (by rwa [variation_initial])
  rw [variation,map_add,map_smul,sub_zero] at he
  have h := A.sub_mem he h₁
  rw [add_sub_cancel_left] at h
  simpa only [inv_smul_smul₀ hS.ne'] using A.smul_mem S⁻¹ h

/-- Every smooth response to the intermediate velocity or to its time
derivative ends in the closed space. This applies at any Sobolev order. -/
theorem transport (hS : 0 < S) (hy : Path k S Y D)
    (ha : IsClosed (A : Set (Sobolev (m:ℝ)))) (hr : Stable m k A)
    (h₀ : realize m (Y 0) ∈ A) (h₁ : realize m (Y S) ∈ A)
    (hf : ∀ t ∈ Icc (0:ℝ) S, realize m (D t) ∈ A) (hs : s ∈ Icc (0:ℝ) S) :
    realize m (speed D Y S) ∈ A ∧
      (∀ W, Linearized Y s S W → W s = speed D Y s → realize m (W S) ∈ A) ∧
      (∀ W, Linearized Y s S W → W s = Y s → realize m (W S) ∈ A) := by
  have hp := preserves hS hy hr h₀ h₁ hf
  have he := terminal_speed hS hy ha hp h₀ h₁ hf
  refine ⟨he,?_,?_⟩
  · intro W hw hi
    have hd := carried (driven hy) hS hp (speed_contact hy hf) ha
      (fun _ ht => speed_sol hy ht) hs hw hi
    simpa only [sub_sub_cancel] using A.sub_mem he hd
  intro W hw hi
  have hd := carried (driven hy) hS hp (variation_contact hy s hf) ha
    (fun _ ht => variation_sol hy s ht) hs hw (hi.trans (variation_initial D Y s).symm)
  have hz : realize m (variation D Y s S) ∈ A := by
    rw [variation,map_add,map_smul]
    exact A.add_mem h₁ (A.smul_mem _ he)
  simpa only [sub_sub_cancel] using A.sub_mem hz hd

/-- Actual homogeneous solutions through both inputs, so the transport
assertion also supplies witnesses in the closed propagator graph. -/
theorem responses (hS : 0 < S) (hy : Path k S Y D)
    (ha : IsClosed (A : Set (Sobolev (m:ℝ)))) (hr : Stable m k A)
    (h₀ : realize m (Y 0) ∈ A) (h₁ : realize m (Y S) ∈ A)
    (hf : ∀ t ∈ Icc (0:ℝ) S, realize m (D t) ∈ A) (hs : s ∈ Icc (0:ℝ) S) :
    (∃ v ∈ A, (realize m (speed D Y s),v) ∈ Graph m Y s S) ∧
      ∃ u ∈ A, (realize m (Y s),u) ∈ Graph m Y s S := by
  have hm : physicalMean (speed D Y s) = 0 := by
    change average (D s - B (Y s)) = 0
    rw [map_sub,show average (D s) = 0 from (hy.force _ hs).2,
      show average (B (Y s)) = 0 from B_mean (hy.motion.sol _ hs),sub_zero]
  obtain ⟨_,h₁',h₂'⟩ := transport hS hy ha hr h₀ h₁ hf hs
  obtain ⟨W,hw,hi,hg⟩ := smooth_pair m (driven hy) hs (speed_sol hy hs) hm
  obtain ⟨U,hu,hj,hg'⟩ := smooth_pair m (driven hy) hs (hy.motion.sol _ hs) (hy.mean _ hs)
  exact ⟨⟨_,h₁' W hw hi,hg⟩,⟨_,h₂' U hu hj,hg'⟩⟩

end SingleControl.Phases.Periodic
