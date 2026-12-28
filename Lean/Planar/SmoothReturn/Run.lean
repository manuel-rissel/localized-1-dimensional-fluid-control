module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.SmoothReturn.Duhamel

/-! # One compact interior support for the transported iterates -/

@[expose] public noncomputable section
namespace Planar.Interior.SmoothReturn
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane}
set_option maxHeartbeats 1500000

open Passage Shifts
open FlowAnalysis.Cutoff (seedCoefficient seedCoefficient_contDiff seedCoefficient_pos
  seedCoefficient_nonneg seedCoefficient_zero)
local notation "μΩ" => volume.restrict Ω
variable {r t s S : ℝ} {x y z : Plane} {ρ g f : Plane → ℝ} {u v : Plane → Plane}
  {D A B : Set Plane} {dom : Domain Ω Γ}

variable {w ξ : ℝ → Plane → ℝ} {U : ℝ → Plane → Plane}
  {n : ℕ} {a b C : ℝ}

open SmoothFlow
variable {Z : VectorField (ℝ × Plane)} {Y : Motion Ω} {W : Data Ω}

/-- A compact interior region containing the images of both the initial support and
the forcing support under all the two-time flow maps of the trajectory. -/
theorem tube (hz : ∀ p, (Z.value p).1 = 1)
    (hi : ∀ s ∈ Icc 0 S, ∀ t ∈ Icc 0 S, MapsTo (motionMap Z s t) Ω Ω)
    (ha : IsCompact A) (hi' : A ⊆ Ω) (hS : 0 ≤ S) :
    ∃ K, IsCompact K ∧ K ⊆ Ω ∧ A ⊆ K ∧ ∀ x, x ∉ K → ∀ s ∈ Icc 0 S,
      ∀ t ∈ Icc 0 S, motionMap Z s t x ∉ A := by
  let F (p : ℝ × ℝ × Plane) := motionMap Z p.1 p.2.1 p.2.2
  let L := Icc 0 S ×ˢ Icc 0 S ×ˢ A
  have hc : IsCompact L := isCompact_Icc.prod (isCompact_Icc.prod ha)
  refine ⟨F '' L,hc.image (smooth_path Z).continuous,?_,?_,?_⟩
  · exact image_subset_iff.mpr (fun _ hp => hi _ hp.1 _ hp.2.1 (hi' hp.2.2))
  · exact fun x hx => ⟨(0,0,x),⟨left_mem_Icc.mpr hS,left_mem_Icc.mpr hS,hx⟩,
      motion_identity Z _ _⟩
  · intro x hx s hs t ht h
    exact hx ⟨(t,s,motionMap Z s t x),⟨ht,hs,h⟩,by dsimp [F]; rw [motion_comp hz,motion_identity]⟩

/-- One choice of representatives and interior neighbourhoods for the full iteration. -/
structure Run (dom : Domain Ω Γ) (Y : Motion Ω) (s S : ℝ) where
  hs : s ∈ Icc 0 S
  Z : VectorField (ℝ × Plane)
  clock : ∀ p, (Z.value p).1 = 1
  velocity : ∀ t ∈ Icc 0 S, Velocity dom (Y.q t) (fun x => (Z.value (t,x)).2)
  valid : ∀ t ∈ Icc 0 S, Y.q t ∈ Passage.valid dom
  G : Packet
  omega : ∀ t ∈ Icc 0 S, ⇑(Y.q t).1 =ᵐ[μΩ] G.f t
  f : Plane → ℝ
  smooth : ContDiff ℝ ∞ f
  A : Set Plane
  compact : IsCompact A
  initial : tsupport f ⊆ A
  forcing : ∀ t ∈ Icc 0 S, tsupport (G.f t) ⊆ A
  ρ : Plane → ℝ
  weight : Weight ρ
  inside : ∀ x ∈ A, Inside Ω ρ x
  K : Set Plane
  region : IsCompact K
  interior : K ⊆ Ω
  subset : A ⊆ K
  outside : ∀ x, x ∉ K → ∀ u ∈ Icc 0 S, ∀ t ∈ Icc 0 S, motionMap Z u t x ∉ A

theorem make_run (hd : WallEvolution.Driven dom Y W S) (hs : s ∈ Icc 0 S)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (hi : tsupport f ⊆ Ω) :
    ∃ R : Run dom Y s S, R.f = f := by
  obtain ⟨V,hv,hvel⟩ := hd.smooth
  obtain ⟨Z,hz,he,_⟩ := WallFlow.suspend dom S hv
  obtain ⟨g,hg,B,hb,hb',hu⟩ := hd.vorticity
  have ha := hc.isCompact.union hb
  have hi' := union_subset hi hb'
  obtain ⟨ρ,hρ,hr⟩ := interior_weight dom ha hi'
  obtain ⟨K,hK,hK',hk,ho⟩ := tube hz (fun _ h₁ _ h₂ =>
    WallFlow.stays_inside dom hv (WallEvolution.tangent hd.euler hv hvel) hz he h₁ h₂) ha hi' (hs.1.trans hs.2)
  refine ⟨⟨hs,Z,hz,?_,fun t ht => (hd.euler t ht).1,⟨g,hg⟩,fun t ht => (hu t ht).2,
    f,hf,_,ha,subset_union_left,fun t ht => (hu t ht).1.trans subset_union_right,
    ρ,hρ,hr,K,hK,hK',hk,ho⟩,rfl⟩
  intro t ht
  filter_upwards [hvel t ht,ae_restrict_mem dom.isOpen.measurableSet] with x hx hx'
  exact hx.trans (he _ ht x (subset_closure hx')).symm

namespace Run

variable (R : Run dom Y s S)

include R in
theorem time (ht : t ∈ Icc s S) : t ∈ Icc 0 S := ⟨R.hs.1.trans ht.1,ht.2⟩

def term : ℕ → Packet
  | 0 => carry R.Z s R.smooth
  | n+1 => duhamel R.Z s (source dom R.weight R.G (term n))

theorem support (n : ℕ) (ht : t ∈ Icc s S) : tsupport ((R.term n).f t) ⊆ R.K := by
  refine closure_minimal ?_ R.region.isClosed
  intro x hx
  by_contra ho
  apply hx
  cases n with
  | zero =>
    change R.f (motionMap R.Z s t x) = 0
    exact image_eq_zero_of_notMem_tsupport
      (fun h => R.outside _ ho s R.hs t (R.time ht) (R.initial h))
  | succ n =>
    let P := source dom R.weight R.G (R.term n)
    change (∫ r in s..t, P.f r (motionMap R.Z r t x)) = 0
    rw [intervalIntegral.integral_of_le ht.1]
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro r hr
    have hr' := R.time (t := r) ⟨hr.1.le,hr.2.trans ht.2⟩
    exact image_eq_zero_of_notMem_tsupport (fun h => R.outside _ ho r hr' t (R.time ht)
      (R.forcing r hr' (source_support dom R.weight R.G (R.term n) r h)))

theorem term_initial (x : Plane) : (R.term 0).f s x = R.f x := by
  simp [term,carry,motion_identity]

theorem term_later (n : ℕ) (x : Plane) : (R.term (n+1)).f s x = 0 := by
  simp [term,duhamel]

end Run

end Planar.Interior.SmoothReturn
