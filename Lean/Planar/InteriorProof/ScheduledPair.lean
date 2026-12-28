module

public import Planar.InteriorProof.Reverse

/-! # The three large jumps and the split at the inserted direction -/

@[expose] public noncomputable section
namespace Planar.Interior.Passage
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane}
set_option maxHeartbeats 1500000

open Seed
variable {K : Type} [MetricSpace K] {ν h a b s S r m T c : ℝ}
  {F : ℝ → H Ω} {E : Submodule ℝ (X Ω)} {dom : Domain Ω Γ} {D : Data Ω}
  {Y : Motion Ω} {Z Z' : Curve Ω K}

def Available (dom : Domain Ω Γ) (E : Submodule ℝ (X Ω)) (Y : Motion Ω) (t : ℝ) : Prop :=
  reconstruction dom.curl_bijective (Y.q t).1 ∈ E

theorem curl_jump (L : C(K,X Ω)) (A : C(K,ℝ)) (z : X Ω) (k : K) :
    curl Ω ((L + A • ContinuousMap.const K z) k) = curl Ω (L k) + A k • curl Ω z := by
  change curl Ω (L k + A k • z) = _
  rw [map_add,map_smul]

theorem rev_start (hend : Available dom E Y S) (b h : ℝ) (Z : Curve Ω K) :
    Schedule ν F E b (Z.state dom S) b (slice dom (Y.backward S) (Z.backward S) h 0) 0 0 := by
  have he : slice dom (Y.backward S) (Z.backward S) h 0 =
      Z.state dom S + (ContinuousMap.const K (-h⁻¹)) • ContinuousMap.const K
        (reconstruction dom.curl_bijective (Y.q S).1) := by
    apply ContinuousMap.ext
    intro k
    apply dom.curl_bijective.injective
    rw [curl_slice,curl_jump,ContinuousMap.const_apply,curl_reconstruction,Curve.curl_state]
    change h⁻¹ • (-(Y.q (S-0)).1) + (Z.q (S-0,k)).1 = _
    rw [sub_zero,smul_neg,neg_smul,add_comm]
  rw [he]
  exact (Schedule.start _ _).jump hend _

theorem rev_middle (hstart : Available dom E Y 0) (m S h : ℝ) (Z : Curve Ω K) :
    Schedule ν F E m (slice dom (Y.backward S) (Z.backward S) h S) m (slice dom Y Z h 0) 0 0 := by
  have he : slice dom Y Z h 0 = slice dom (Y.backward S) (Z.backward S) h S +
      (ContinuousMap.const K (h⁻¹ + h⁻¹)) • ContinuousMap.const K
        (reconstruction dom.curl_bijective (Y.q 0).1) := by
    apply ContinuousMap.ext
    intro k
    apply dom.curl_bijective.injective
    rw [curl_slice,curl_jump,ContinuousMap.const_apply,curl_reconstruction,curl_slice]
    change _ = h⁻¹ • (-(Y.q (S-S)).1) + (Z.q (S-S,k)).1 + _
    rw [sub_self,smul_neg,add_smul]
    abel
  rw [he]
  exact (Schedule.start _ _).jump hstart _

theorem forward_end (hend : Available dom E Y S) (T h : ℝ) (Z : Curve Ω K) :
    Schedule ν F E T (slice dom Y Z h S) T (Z.state dom S) 0 0 := by
  have he : Z.state dom S = slice dom Y Z h S +
      (ContinuousMap.const K (-h⁻¹)) • ContinuousMap.const K
        (reconstruction dom.curl_bijective (Y.q S).1) := by
    apply ContinuousMap.ext
    intro k
    apply dom.curl_bijective.injective
    rw [Curve.curl_state, curl_jump, ContinuousMap.const_apply,curl_reconstruction,curl_slice,neg_smul]
    abel
  rw [he]
  exact (Schedule.start _ _).jump hend _

variable [CompactSpace K]

/-- Construct both schedules on one clock, leaving a possible discrepancy
at s. This permits smooth approximations of rough inserted directions. -/
theorem scheduled_pair
    (hD : D ∈ valid dom) (hjump : reconstruction dom.curl_bijective D.1 ∈ E)
    (hstart : Available dom E Y 0) (hend : Available dom E Y S)
    (hν : 0 < ν) (ha : 0 < a) (hs : s ∈ Icc 0 S)
    (hf : MemLp F 2 (volume.restrict (Icc 0 T)))
    (hy : Euler dom Y D 0 S) (hbound : BoundedBy Y 0 S a)
    (hz : Accuracy dom ν Y Z 0 S c) (hz' : Accuracy dom ν Y Z' s S c) :
    ∀ᶠ h : ℝ in 𝓝 0, 0 < h → ∀ b : ℝ, 0 < b → T-b = 2*S*h →
      ∃ r : ℝ, Schedule ν F E b (Z.state dom S) r (slice dom Y Z h s)
        (exponent a h b r) (cost ν h c F b r) ∧
        Schedule ν F E r (slice dom Y Z' h s) T (Z'.state dom S)
        (exponent a h r T) (cost ν h c F r T) := by
  filter_upwards [ready hbound.backward hz.backward,
    ready (hbound.mono le_rfl hs.2) (hz.mono le_rfl hs.2),
    ready (hbound.mono hs.1 le_rfl) hz'] with h hr hu hv hh b hb hT
  let m := b + S*h
  let r := m + s*h
  have hS := hs.1.trans hs.2
  have hm : b ≤ m := le_add_of_nonneg_right (mul_nonneg hS hh.le)
  have hmr : m ≤ r := le_add_of_nonneg_right (mul_nonneg hs.1 hh.le)
  have hrT : T-r = (S-s)*h := by unfold r m; linarith
  have hrt : r ≤ T := sub_nonneg.mp (by rw [hrT]; exact mul_nonneg (sub_nonneg.mpr hs.2) hh.le)
  have hf' (t : ℝ) (ht : t ≤ T) : MemLp F 2 (volume.restrict (Icc 0 t)) :=
    hf.mono_measure (Measure.restrict_mono_set _ (Icc_subset_Icc_right ht))
  have p := leg hD hjump hν hh ha.le hb.le hS (T := m)
    (by unfold m; ring) (hf' _ (hmr.trans hrt)) hy.backward hz.backward hr
  have q := leg hD hjump hν hh ha.le (hb.le.trans hm) hs.1 (T := r)
    (by unfold r; ring) (hf' _ hrt) (hy.mono le_rfl hs.2) (hz.mono le_rfl hs.2) hu
  have e := leg hD hjump hν hh ha.le ((hb.le.trans hm).trans hmr) hs.2 hrT hf
    (hy.mono hs.1 le_rfl) hz' hv
  refine ⟨r,?_,?_⟩
  · have j := Passage.append (Passage.append (Passage.append (rev_start hend b h Z) p)
      (rev_middle hstart m S h Z)) q
    simpa only [zero_add,add_zero,exponent_add,cost_add hb.le hm hmr hrt hf] using j
  · simpa only [add_zero] using Passage.append e (forward_end hend T h Z')

end Planar.Interior.Passage
