module

public import Planar.InteriorProof.RunLeg

/-! # Reversing the Euler path and its first-order correction -/

@[expose] public noncomputable section
namespace Planar.Interior.Passage
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane}
set_option maxHeartbeats 1500000

variable {K : Type} [MetricSpace K] {ν a c s t S : ℝ} {dom : Domain Ω Γ}
  {D : Data Ω} {Y : Motion Ω} {Z : Curve Ω K}

def Motion.backward (Y : Motion Ω) (S : ℝ) : Motion Ω where
  q t := -Y.q (S-t)
  r t := Y.r (S-t)
  cont := (Y.cont.comp (continuous_const.sub continuous_id)).neg
  slope := Y.slope.comp (continuous_const.sub continuous_id)
  deriv t := by
    have h := ((Y.deriv (S-t)).scomp t ((hasDerivAt_id' t).const_sub S)).neg
    rw [neg_smul, one_smul, neg_neg] at h
    exact h

def Curve.backward (Z : Curve Ω K) (S : ℝ) : Curve Ω K where
  q x := Z.q (S-x.1, x.2)
  r x := -Z.r (S-x.1, x.2)
  cont := Z.cont.comp ((continuous_const.sub continuous_fst).prodMk continuous_snd)
  slope := (Z.slope.comp ((continuous_const.sub continuous_fst).prodMk continuous_snd)).neg
  deriv t k := by
    have h := (Z.deriv (S-t) k).scomp t ((hasDerivAt_id' t).const_sub S)
    rw [neg_smul, one_smul] at h
    exact h

theorem reflect_time {u : ℝ} (hu : u ∈ Icc 0 S) : S-u ∈ Icc 0 S :=
  ⟨sub_nonneg.mpr hu.2, sub_le_self _ hu.1⟩

theorem Euler.backward (hy : Euler dom Y D 0 S) :
    Euler dom (Y.backward S) D 0 S := by
  intro u hu
  obtain ⟨hv,he⟩ := hy _ (reflect_time hu)
  refine ⟨(valid dom).neg_mem hv,?_⟩
  change Y.r (S-u) = D.1 - (-(Y.q (S-u)).2.2.1) (-(Y.q (S-u)).1)
  rw [neg_apply, map_neg, neg_neg, he]

theorem defect_neg (ν : ℝ) (Y Z : Data Ω) (r : Scalar Ω) :
    defect ν (-Y) Z (-r) = -defect ν Y Z r := by
  change ν • (-Y.2.2.2) - ((-Y.2.2.1) Z.1 + Z.2.2.1 (-Y.1)) - (-r) = _
  rw [neg_apply, map_neg, smul_neg]
  unfold defect linearized
  abel

theorem Accuracy.backward (hz : Accuracy dom ν Y Z 0 S c) :
    Accuracy dom ν (Y.backward S) (Z.backward S) 0 S c := by
  intro u hu k
  obtain ⟨hv,he⟩ := hz _ (reflect_time hu) k
  refine ⟨hv,?_⟩
  change ‖defect ν (-Y.q (S-u)) (Z.q (S-u,k)) (-Z.r (S-u,k))‖ < c
  rw [defect_neg, norm_neg]
  exact he

theorem BoundedBy.backward (ha : BoundedBy Y 0 S a) :
    BoundedBy (Y.backward S) 0 S a := by
  intro u hu
  change 2 * ‖-(Y.q (S-u)).2.2.1‖ + 1 < a
  rw [norm_neg]
  exact ha _ (reflect_time hu)

theorem Euler.mono (hy : Euler dom Y D 0 S) (hs : 0 ≤ s) (ht : t ≤ S) :
    Euler dom Y D s t := fun _ hu => hy _ (Icc_subset_Icc hs ht hu)

theorem Accuracy.mono (hz : Accuracy dom ν Y Z 0 S c) (hs : 0 ≤ s) (ht : t ≤ S) :
    Accuracy dom ν Y Z s t c := fun _ hu => hz _ (Icc_subset_Icc hs ht hu)

theorem BoundedBy.mono (ha : BoundedBy Y 0 S a) (hs : 0 ≤ s) (ht : t ≤ S) :
    BoundedBy Y s t a := fun _ hu => ha _ (Icc_subset_Icc hs ht hu)

end Planar.Interior.Passage
