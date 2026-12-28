module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ScalarForcing.Arc

/-!
# Time reversal and injection in the affine equation

The affine source changes sign under the reversed Euler background. A
homogeneous solution can then be added on the last part of the forward arc.
-/
@[expose] public section
noncomputable section
namespace ControlFoundations.ScalarForcing.Coast

open Set FlowAnalysis RealSmoothSobolev PhysicalPhaseSpace
open CoreTransportSobolev ViscousProfiles PhysicalQuadratic MixedLinearity

attribute [local irreducible] TorusSobolev.HasOrder
set_option maxHeartbeats 800000

variable {ν τ s : ℝ} {Y V Z : ℝ → SmoothField}

private theorem reflected {t : ℝ} (ht : t ∈ Icc (0:ℝ) τ) : τ-t ∈ Icc (0:ℝ) τ :=
  ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩

theorem Euler.reverse (hY : Euler τ Y) : Euler τ (fun t => -Y (τ-t)) := by
  refine ⟨fun _ ht => solenoidalFields.neg_mem (hY.sol _ (reflected ht)),?_⟩
  intro n t ht
  have hd := (hY.deriv n _ (reflected ht)).scomp t ((hasDerivAt_id' t).const_sub τ)
  have he : selfConvection n ((-1 : ℝ) • Y (τ-t) : SmoothField) (smooth _) (periodic _) =
      (-1 : ℝ)^2 • selfConvection n (Y (τ-t)) (smooth _) (periodic _) :=
    selfConvection_smul n _ (smooth _) (periodic _) _
  rw [show (-1 : ℝ) • Y (τ-t) = -Y (τ-t) from neg_one_smul ℝ (Y (τ-t)),neg_sq,one_pow,one_smul] at he
  rw [neg_one_smul,neg_neg] at hd
  simp only [he,map_neg]
  exact hd.neg

theorem Euler.initial (hY : Euler τ Y) (hs : s ≤ τ) : Euler s Y :=
  ⟨fun _ ht => hY.sol _ ⟨ht.1,ht.2.trans hs⟩,
   fun n _ ht => hY.deriv n _ ⟨ht.1,ht.2.trans hs⟩⟩

private theorem shifted (hs : 0 ≤ s) {t : ℝ} (ht : t ∈ Icc (0:ℝ) (τ-s)) :
    s+t ∈ Icc (0:ℝ) τ := ⟨add_nonneg hs ht.1,by linarith [ht.2]⟩

theorem Euler.tail (hY : Euler τ Y) (hs : 0 ≤ s) :
    Euler (τ-s) (fun t => Y (s+t)) := by
  refine ⟨fun _ ht => hY.sol _ (shifted hs ht),?_⟩
  intro n t ht
  have hd := (hY.deriv n _ (shifted hs ht)).scomp t ((hasDerivAt_id' t).const_add s)
  rw [one_smul] at hd
  exact hd

theorem Affine.forward (hV : Affine ν τ (fun t => -Y (τ-t)) V) :
    Affine ν τ Y (fun t => V (τ-t)) := by
  refine ⟨fun _ ht => hV.sol _ (reflected ht),?_⟩
  intro n t ht
  have hd := (hV.deriv n _ (reflected ht)).scomp t ((hasDerivAt_id' t).const_sub τ)
  have he : viscousSobolev n ((-1 : ℝ) • Y t : SmoothField) (smooth _) (periodic _) =
      (-1 : ℝ) • viscousSobolev n (Y t) (smooth _) (periodic _) :=
    viscousSobolev_smul n _ (smooth _) (periodic _) _
  have hm : projectedMixed n ((-1 : ℝ) • Y t : SmoothField) (V (τ-t))
      (smooth _) (smooth _) (periodic _) (periodic _) =
      (-1 : ℝ) • projectedMixed n (Y t) (V (τ-t)) (smooth _) (smooth _) (periodic _) (periodic _) :=
    projectedMixed_smul_left n _ _ (smooth _) (smooth _) (periodic _) (periodic _) _
  rw [show (-1 : ℝ) • Y t = -Y t from neg_one_smul ℝ (Y t),neg_one_smul] at he hm
  rw [sub_sub_cancel,he,hm,neg_one_smul,smul_neg,neg_sub_neg,neg_sub] at hd
  exact hd

theorem Affine.initial (hV : Affine ν τ Y V) (hs : s ≤ τ) : Affine ν s Y V :=
  ⟨fun _ ht => hV.sol _ ⟨ht.1,ht.2.trans hs⟩,
   fun n _ ht => hV.deriv n _ ⟨ht.1,ht.2.trans hs⟩⟩

theorem Affine.tail (hV : Affine ν τ Y V) (hs : 0 ≤ s) :
    Affine ν (τ-s) (fun t => Y (s+t)) (fun t => V (s+t)) := by
  refine ⟨fun _ ht => hV.sol _ (shifted hs ht),?_⟩
  intro n t ht
  have hd := (hV.deriv n _ (shifted hs ht)).scomp t ((hasDerivAt_id' t).const_add s)
  rw [one_smul] at hd
  exact hd

theorem Affine.inject (hV : Affine ν τ Y V) (hZ : Homogeneous τ Y Z) (c : ℝ) :
    Affine ν τ Y (fun t => V t + c • Z t) := by
  refine ⟨fun _ ht => solenoidalFields.add_mem (hV.sol _ ht)
    (solenoidalFields.smul_mem _ (hZ.sol _ ht)),?_⟩
  intro n t ht
  have hm : projectedMixed n (Y t) (V t + c • Z t : SmoothField)
      (smooth _) (smooth _) (periodic _) (periodic _) =
      projectedMixed n (Y t) (V t) (smooth _) (smooth _) (periodic _) (periodic _) +
      projectedMixed n (Y t) (c • Z t : SmoothField) (smooth _) (smooth _) (periodic _) (periodic _) :=
    projectedMixed_add_right n (Y t) (V t) (c • Z t : SmoothField)
      (smooth _) (smooth _) (smooth _) (periodic _) (periodic _) (periodic _)
  have he : projectedMixed n (Y t) (c • Z t : SmoothField) (smooth _) (smooth _) (periodic _) (periodic _) =
      c • projectedMixed n (Y t) (Z t) (smooth _) (smooth _) (periodic _) (periodic _) :=
    projectedMixed_smul_right n _ _ (smooth _) (smooth _) (periodic _) (periodic _) _
  have hd := (hV.deriv n _ ht).add ((hZ.deriv n _ ht).const_smul c)
  rw [smul_neg,← sub_eq_add_neg,sub_sub] at hd
  simp only [hm,he,map_add,map_smul]
  exact hd

end ControlFoundations.ScalarForcing.Coast
