module
public import SingleControl.DiskOrbit
public import Planar.TwoDisk.ClosedSupport

/-!
# Pure translations for the quarter-radius seed

The carrier argument adapts the joint rotation in `Planar.TwoDisk.Pair`
to a seed supported in the disk of radius R/4. We then prove local
mobility for a pair of admissible centres, and use connectedness to
obtain all the required differences of translates.
-/
@[expose] public noncomputable section
namespace SingleControl.Disk
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar Planar.Interior Shifts Metric TwoDisk
open scoped Topology ComplexConjugate
set_option maxHeartbeats 1500000
variable {Ω Γ O B : Set Plane} {m n y d q α β w : ℂ} {b R L κ η ρ r : ℝ}
  {A M C v : Plane → Plane} {E : Submodule ℝ (Plane → Plane)}
local notation "χ" => Complex.equivRealProdCLM
local notation "ℭ" => Complex.equivRealProdCLM.symm
local notation "τ" => Planar.Rotations.turn

/-- Open support version, after increasing the auxiliary radius b. -/
structure Arrangement (O : Set Plane) (m n : ℂ) (b R L κ η : ℝ)
    (A M C : Plane → Plane) : Prop where
  geo : Geometry m n b R L
  inside : disk (χ 0) L ⊆ O
  outer : Supported O A
  middle : Supported (disk (χ m) b) M
  small : Supported (disk (χ n) (R/4)) C
  first : Steady A
  second : Steady M
  third : Steady C
  rigid : Core A 0 L κ
  rigidM : Core M m R η
  rate : κ ≠ 0
  rateM : η ≠ 0
  nonzero : C ≠ 0

namespace Arrangement
variable (h : Arrangement O m n b R L κ η A M C)
include h

theorem smallB : Supported (disk (χ n) b) C :=
  h.small.mono (subdisk_same (by linarith [h.geo.radius]) (by linarith [h.geo.radius,h.geo.bound]))

theorem middleL : Supported (disk (χ 0) L) M := h.middle.mono (h.geo.inner rfl)
theorem smallL : Supported (disk (χ 0) L) C := h.smallB.mono (h.geo.inner h.geo.orbit)

theorem pair : Supported (disk (χ 0) L) (M+C) := h.middleL.add h.smallL

theorem whole : Supported O (A+M+C) :=
  (h.outer.add (h.middleL.mono h.inside)).add (h.smallL.mono h.inside)

theorem steady_pair : Steady (M+C) := by
  apply h.second.add h.third
  exact ((disjoint_disks h.geo.positive h.geo.positive
    (show b+b ≤ ‖n-m‖ by linarith [h.geo.separation])).mono h.smallB.inside h.middle.inside).symm

theorem separated_pair : Separates (M+C) 0 := by
  obtain ⟨ℓ,hℓ⟩ := h.geo.half
  have hpos (x : Plane) (hx : x ∈ tsupport (M+C)) : 0 < ℓ (ℭ x) := by
    apply (hℓ _ _).2
    rcases tsupport_add M C hx with hx'|hx'
    · exact .inl (mem_closedBall.mpr (by rw [dist_eq_norm]
                                         exact ((mem_center h.geo.positive).mp (h.middle.inside hx')).le))
    · exact .inr (mem_closedBall.mpr (by rw [dist_eq_norm]
                                         exact ((mem_center h.geo.positive).mp (h.smallB.inside hx')).le))
  refine ⟨-1,by simp,Set.disjoint_left.mpr ?_⟩
  intro x hx hy
  have hh := hpos _ (rotate_support hy)
  simp only [code_pivot,map_neg,map_one,Rotations.turn,sub_zero,neg_one_mul,zero_add] at hh
  linarith [hpos _ hx]

/-- The first rotation and the subtraction of the available control. -/
theorem eliminated (hr : Rotates O E) (hw : A+M+C ∈ E) (ha : ‖α‖ = 1) :
    rotate 0 α (M+C) - M - C ∈ E := by
  apply Rotations.eliminate_large E hw
  rw [add_assoc] at hw
  exact hr h.outer h.first h.geo.large h.inside h.rigid h.rate h.pair h.steady_pair
    h.separated_pair hw ha

theorem moved_apart (ha : ‖α‖ = 1) (hm : 2*b < ‖α*m-m‖) (hn : 2*b < ‖α*n-m‖) :
    Disjoint (tsupport (rotate 0 α (M+C))) (tsupport M) := by
  rw [rotate_add]
  apply Disjoint.mono_left (tsupport_add _ _)
  rw [disjoint_union_left]
  have hb := h.geo.positive
  exact ⟨(disjoint_disks hb hb (show b+b ≤ ‖α*m-m‖ by linarith)).mono
      (h.middle.about hb ha).inside h.middle.inside,
    (disjoint_disks hb hb (show b+b ≤ ‖α*n-m‖ by linarith)).mono
      (h.smallB.about hb ha).inside h.middle.inside⟩

theorem moved_core (ha : ‖α‖ = 1) (hm : 2*b < ‖α*m-m‖) :
    Core (rotate 0 α (M+C) - M) (α*m) R η := by
  have hm' := h.rigidM.rotate h.geo.radius 0 ha
  simp only [Rotations.turn,zero_add,sub_zero] at hm'
  apply hm'.congr
  intro x hx
  have hb := h.geo.positive
  have hx' := subdisk_same h.geo.radius h.geo.bound hx
  have hd : b+b ≤ ‖α*m-α*n‖ := by
    rw [← mul_sub,norm_mul,ha,one_mul,norm_sub_rev]
    linarith [h.geo.separation]
  have h₁ : x ∉ tsupport (rotate 0 α C) :=
    fun h' => Set.disjoint_left.mp (disjoint_disks hb hb hd) hx' ((h.smallB.about hb ha).inside h')
  have h₂ : x ∉ tsupport M := fun h' =>
    Set.disjoint_left.mp (disjoint_disks hb hb (show b+b ≤ ‖α*m-m‖ by linarith)) hx'
      (h.middle.inside h')
  rw [rotate_add,Pi.sub_apply,Pi.add_apply,image_eq_zero_of_notMem_tsupport h₁,
    image_eq_zero_of_notMem_tsupport h₂,add_zero,sub_zero]

/-- The auxiliary carrier with all the properties needed for the next
rotation. Neither `Y` nor `C` is required to belong to the subspace. -/
theorem carrier (hr : Rotates O E) (hw : A+M+C ∈ E) (hd : d ∈ allowed m n b) :
    ∃ Y : Plane → Plane, Supported O Y ∧ Steady Y ∧ Core Y d R η ∧ Y-C ∈ E := by
  obtain ⟨α,ha,rfl,hm,hn⟩ := hd
  exact ⟨_,(((h.pair.turn h.geo.large ha).sub h.middleL).mono h.inside),
    (h.steady_pair.rotate h.pair.smooth ha 0).sub h.second (h.moved_apart ha hm hn),
    h.moved_core ha hm,h.eliminated hr hw ha⟩

/-- Rotate one already available difference about any admissible centre. -/
theorem step (hr : Rotates O E) (hw : A+M+C ∈ E) (hd : d ∈ allowed m n b)
    (hv : Supported (disk (χ y) (R/4)) v) (hs : Steady v)
    (hdist : Room R (R/4) y d)
    (he : v-C ∈ E) (ha : ‖α‖ = 1) : rotate d α v - C ∈ E := by
  obtain ⟨Y,hY,hYs,hYc,hYe⟩ := h.carrier hr hw hd
  have hρ : 0 < R/4 := by linarith [h.geo.radius]
  have hsub : disk (χ y) (R/4) ⊆ disk (χ d) R := by
    apply subdisk hρ h.geo.radius
    rw [dist_eq_norm,ContinuousLinearEquiv.symm_apply_apply,ContinuousLinearEquiv.symm_apply_apply]
    linarith [hdist.2]
  have hdiff : Y + -v ∈ E := by
    rw [show Y + -v = (Y-C) - (v-C) by abel]
    exact E.sub_mem hYe he
  have hrot := hr hY hYs h.geo.radius ((h.geo.core hd).trans h.inside) hYc h.rateM
    (hv.neg.mono hsub) hs.neg (hv.half hρ hdist.1.le).neg hdiff ha
  rw [rotate_neg] at hrot
  rw [show rotate d α v - C = (Y-C) - (Y + -rotate d α v) by abel]
  exact E.sub_mem hYe hrot

/-- Apply a rotation and a counter-rotation about different centres. -/
theorem forward (hr : Rotates O E) (hw : A+M+C ∈ E) (hd : d ∈ allowed m n b)
    (hq : q ∈ allowed m n b) (hβ : ‖β‖ = 1)
    (h₁ : Room R (R/4) y q) (h₂ : Room R (R/4) (τ q β⁻¹ y) d)
    (he : relocate (χ n) (χ y) C - C ∈ E) :
    relocate (χ n) (χ (y + (1-β)*(d-q))) C - C ∈ E := by
  have ha : ‖β⁻¹‖ = 1 := by rw [norm_inv,hβ,inv_one]
  have hi : β * β⁻¹ = 1 := mul_inv_cancel₀ (by intro hβ'; simp [hβ'] at hβ)
  have hρ : 0 < R/4 := by linarith [h.geo.radius]
  have hs := h.small.relocate (χ y)
  have ht := h.third.relocate (χ n) (χ y)
  have hq' := h.step hr hw hq hs ht h₁ he ha
  have hd' := h.step hr hw hd (hs.around hρ q ha) (ht.rotate hs.smooth ha q) h₂ hq' hβ
  let z := y + (1-β)*(d-q)
  have hm (x : ℂ) : τ d β (τ q β⁻¹ x) = x + (z-y) := by
    rw [Rotations.two_turns _ _ _ _ _ hi]
    unfold z
    ring
  have he' : relocate (χ y) (χ z) (relocate (χ n) (χ y) C) = relocate (χ n) (χ z) C := by
    funext x
    unfold relocate
    congr 1
    abel
  rwa [counter_rotate ha hβ hi hm,he'] at hd'

theorem eventually_forward (hr : Rotates O E) (hw : A+M+C ∈ E) (hd : d ∈ allowed m n b)
    (hq : q ∈ allowed m n b) (h₁ : Room R (R/4) y q) (h₂ : Room R (R/4) y d)
    {β x : ℂ → ℂ} (hc : ContinuousAt β 0) (he : β 0 = 1)
    (hu : ∀ᶠ t in 𝓝 (0:ℂ), ‖β t‖ = 1) (hx : ContinuousAt x 0) (hx' : x 0 = y) :
    ∀ᶠ t in 𝓝 (0:ℂ), relocate (χ n) (χ (x t)) C - C ∈ E →
      relocate (χ n) (χ (x t + (1-β t)*(d-q))) C - C ∈ E := by
  have hc' : ContinuousAt (fun t => τ q (β t)⁻¹ (x t)) 0 := by
    unfold Rotations.turn
    exact continuousAt_const.add ((hc.inv₀ (by simp [he])).mul (hx.sub continuousAt_const))
  filter_upwards [hu,hx.eventually ((Room.open_set R (R/4) q).mem_nhds
    (show Room R (R/4) (x 0) q by rwa [hx'])),
    hc'.eventually ((Room.open_set R (R/4) d).mem_nhds
      (show Room R (R/4) (τ q (β 0)⁻¹ (x 0)) d by
        simpa [Rotations.turn,he,hx'] using h₂))] with t hut ht ht'
  exact h.forward hr hw hd hq hut ht ht'

theorem allows (hr : Rotates O E) (hw : A+M+C ∈ E) (hd : d ∈ allowed m n b)
    (hq : q ∈ allowed m n b) (h₁ : Room R (R/4) y q) (h₂ : Room R (R/4) y d) :
    Allows (fun x => relocate (χ n) (χ x) C - C ∈ E) y (d-q) := by
  intro β hc he hu
  refine ⟨continuousAt_const.sub hc,by simp [he],?_⟩
  intro x hx hx'
  let z := fun t => x t + (1-β t)*(d-q)
  have hz : ContinuousAt z 0 :=
    hx.add ((continuousAt_const.sub hc).mul continuousAt_const)
  filter_upwards [h.eventually_forward hr hw hd hq h₁ h₂ hc he hu hx hx',
    h.eventually_forward hr hw hq hd h₂ h₁ hc he hu hz (by simp [z,hx',he])] with t ht ht'
  rw [show z t + (1-β t)*(q-d) = x t by unfold z; ring] at ht'
  exact ⟨ht,ht'⟩

theorem translations (hr : Rotates O E) (hw : A+M+C ∈ E) :
    ∀ x ∈ disk (χ n) (3*(R/4)), relocate (χ n) x C - C ∈ E := by
  intro x hx
  let P := fun y => relocate (χ n) (χ y) C - C ∈ E
  have hρ : 0 < R/4 := by linarith [h.geo.radius]
  have h₀ : P n := by
    have he : relocate (χ n) (χ n) C = C := by funext x; simp [relocate]
    unfold P
    rw [he,sub_self]
    exact E.zero_mem
  have hx' : ℭ x ∈ ball n (3*(R/4)) := by
    rw [mem_ball,dist_eq_norm]
    exact (mem_center (by positivity)).mp hx
  have h' : P n ↔ P (ℭ x) := by
    refine (convex_ball n (3*(R/4))).isPreconnected.induction₂
      (fun a b => P a ↔ P b) ?_ (fun _ _ _ _ _ _ => Iff.trans)
      (fun _ _ _ _ => Iff.symm) (mem_ball_self (by positivity)) hx'
    intro y hy
    rw [mem_ball,dist_eq_norm] at hy
    obtain ⟨d,hd,q,hq,hn,h₁,h₂⟩ := two_centres h.geo hρ (by linarith) hy
    exact ((h.allows hr hw hd hq h₂ h₁).locally (sub_ne_zero.mpr hn)).filter_mono
      nhdsWithin_le_nhds
  simpa only [P,ContinuousLinearEquiv.apply_symm_apply] using h'.mp h₀

end Arrangement

/-- The hypotheses in the common planar chart of the two-disk criterion. -/
structure ClosedArrangement (O : Set Plane) (m n : ℂ) (b R L κ η : ℝ)
    (A M C : Plane → Plane) : Prop where
  geo : Geometry m n b R L
  inside : closure (disk (χ 0) L) ⊆ O
  outer : Supported O A
  middle : Supported {x | Profile.sq (x-χ m) ≤ b^2} M
  small : Supported (disk (χ n) (R/4)) C
  first : Steady A
  second : Steady M
  third : Steady C
  rigid : Core A 0 L κ
  rigidM : Core M m R η
  rate : κ ≠ 0
  rateM : η ≠ 0
  nonzero : C ≠ 0

namespace ClosedArrangement
variable (h : ClosedArrangement O m n b R L κ η A M C)
include h

theorem toArrangement : ∃ b' : ℝ, b < b' ∧ Arrangement O m n b' R L κ η A M C := by
  obtain ⟨b',hb,hg⟩ := h.geo.enlarge
  refine ⟨b',hb,hg,subset_closure.trans h.inside,h.outer,h.middle.mono ?_,h.small,
    h.first,h.second,h.third,h.rigid,h.rigidM,h.rate,h.rateM,h.nonzero⟩
  intro x hx
  exact lt_of_le_of_lt (show Profile.sq (x-χ m) ≤ b^2 from hx)
    (pow_lt_pow_left₀ hb h.geo.positive.le (by decide))

theorem whole : Supported O (A+M+C) := by
  obtain ⟨_,_,hs⟩ := h.toArrangement
  exact hs.whole

theorem scale {s₁ s₂ s₃ : ℝ} (hs : s₁*s₂*s₃ ≠ 0) :
    ClosedArrangement O m n b R L (s₁*κ) (s₂*η) (s₁ • A) (s₂ • M) (s₃ • C) := by
  obtain ⟨h₁₂,h₃⟩ := mul_ne_zero_iff.mp hs
  obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp h₁₂
  exact ⟨h.geo,h.inside,h.outer.smul _,h.middle.smul _,h.small.smul _,h.first.smul _,
    h.second.smul _,h.third.smul _,h.rigid.smul _,h.rigidM.smul _,mul_ne_zero h₁ h.rate,
    mul_ne_zero h₂ h.rateM,smul_ne_zero h₃ h.nonzero⟩

end ClosedArrangement

end SingleControl.Disk
