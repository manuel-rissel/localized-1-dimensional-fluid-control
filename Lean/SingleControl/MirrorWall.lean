module
public import SingleControl.MirrorLine

/-! # The reflection condition in physical coordinates -/

@[expose] public noncomputable section
namespace SingleControl.Reflection
open LocalizedBoundary LocalizedBoundary.Spatial Set Filter
open Planar.ArcControl Planar.InletProof SingleControl.Inlet
open scoped InnerProductSpace ContDiff Topology
variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {S : Mirror} {p : Densities c} {φ : ℝ → ℝ}
local notation "R" => Planar.ArcControl.region c

open Classical in
/-- Extension by zero from the two wall arcs to the whole plane.
The second component vanishes on the outlet for an inlet trace. -/
def onWall (c : Arcs Ω Γ) (w : ℝ → ℝ) (x : Plane) : ℝ :=
  if h : ∃ y ∈ Planar.ArcControl.region c, c.ξ y = x then w h.choose else 0

theorem onWall_value (w : ℝ → ℝ) {x : ℝ} (hx : x ∈ R) :
    onWall c w (c.ξ x) = w x := by
  have h : ∃ y ∈ R, c.ξ y = c.ξ x := ⟨x,hx,rfl⟩
  have hs : R ⊆ Icc 0 c.L ∪ Icc c.d c.e :=
    union_subset_union Ioo_subset_Icc_self Ioo_subset_Icc_self
  rw [onWall,dite_eq_left h,c.inj (hs h.choose_spec.1) (hs hx) h.choose_spec.2]

theorem onWall_off (w : ℝ → ℝ) {x : Plane} (hx : x ∉ c.ξ '' R) :
    onWall c w x = 0 := dite_eq_right hx

def Invariant (S : Mirror) (p : Densities c) (φ : ℝ → ℝ) : Prop :=
  S.act '' Ω = Ω ∧ (∀ x, onWall c (flux p) (S.act x) = onWall c (flux p) x) ∧
    ∀ x, onWall c φ (S.act x) = -onWall c φ x

theorem Geometric.invariant (h : Geometric S p φ) : Invariant S p φ := by
  have hp (x : Plane) : onWall c (flux p) (S.act x) = onWall c (flux p) x ∧
      onWall c φ (S.act x) = -onWall c φ x := by
    by_cases hx : x ∈ c.ξ '' R
    · obtain ⟨y,hy,rfl⟩ := hx
      obtain ⟨z,hz,he,hf,ht⟩ := h.pointwise y hy
      rw [← he,onWall_value _ hy,onWall_value _ hz,onWall_value _ hy,onWall_value _ hz]
      exact ⟨hf,ht⟩
    · have hn : S.act x ∉ c.ξ '' R := by
        rintro ⟨z,hz,he⟩
        obtain ⟨w,hw,he',_⟩ := h.pointwise z hz
        rw [he,S.act_twice] at he'
        exact hx ⟨w,hw,he'⟩
      simp only [onWall_off _ hx,onWall_off _ hn,neg_zero,and_self]
  exact ⟨Subset.antisymm h.maps.image_subset (fun x hx => ⟨_,h.maps hx,S.act_twice x⟩),
    fun x => (hp x).1,fun x => (hp x).2⟩

theorem Invariant.geometric (h : Invariant S p φ) : Geometric S p φ := by
  refine ⟨mapsTo_iff_image_subset.mpr h.1.le,fun x hx => ?_⟩
  have hf := h.2.1 (c.ξ x)
  have ht := h.2.2 (c.ξ x)
  rw [onWall_value _ hx] at hf ht
  have hy : S.act (c.ξ x) ∈ c.ξ '' R :=
    by_contra fun hn => flux_ne p hx (hf.symm.trans (onWall_off _ hn))
  obtain ⟨y,hy,he⟩ := hy
  rw [← he,onWall_value _ hy] at hf ht
  exact ⟨y,hy,he,hf,ht⟩

/-- Assertion (i), with the reflecting line specified by any point
and a unit direction. -/
def NoReflection (p : Densities c) (φ : ℝ → ℝ) : Prop :=
  ¬ ∃ o u : Vec, ∃ hu : ‖u‖ = 1, Invariant (line o u hu) p φ

theorem noReflection_iff : NoReflection p φ ↔ ¬ ∃ S, Symmetric S p φ := by
  unfold NoReflection
  apply not_congr
  constructor
  · rintro ⟨o,u,hu,h⟩
    exact ⟨_,h.geometric.symmetric⟩
  · rintro ⟨S,h⟩
    obtain ⟨o,u,hu,rfl⟩ := S.as_line
    exact ⟨_,_,hu,h.geometric.invariant⟩

theorem noReflection_of_test (ht : Trace c φ) (h : InletTest p φ) :
    NoReflection p φ :=
  noReflection_iff.mpr fun ⟨S,hs⟩ => no_mirror ht h ⟨S,hs.geometric⟩

theorem noReflection_of_moment (ht : Trace c φ) (hm : moment p φ ≠ 0) :
    Overlap p φ ∧ NoReflection p φ :=
  ⟨overlap_of_moment p ht hm,noReflection_of_test ht (test_of_moment ht hm)⟩

theorem noReflection_of_height (ht : Trace c φ) (hh : HeightTest p φ) :
    NoReflection p φ := by
  apply noReflection_of_test ht
  refine ⟨hh.overlap,?_⟩
  rintro ⟨he,ho⟩
  obtain ⟨t,_,_,i,hi,hd⟩ := hh
  have he' : p.u ∘ (fun x => c.L - x) = p.u := funext he
  have h := ((p.smooth_u.differentiable (by simp) (c.L-i.val)).hasDerivAt.comp i.val
    ((hasDerivAt_id' i.val).const_sub c.L)).deriv
  rw [he'] at h
  have hs : deriv p.u (c.L-i.val) = -deriv p.u i.val := by linarith
  let j : Fibre p t := ⟨c.L-i.val,(he _).trans i.property⟩
  have hn : i ≠ j := by
    intro h
    have h' : i.val = c.L-i.val := congrArg Subtype.val h
    have hz := ho i.val
    rw [← h'] at hz
    exact left_ne_zero_of_mul (left_ne_zero_of_mul hi) (by linarith)
  apply hd j hn
  change weight p φ i.val = weight p φ (c.L-i.val)
  rw [weight,weight,ho,hs,abs_neg,neg_mul_neg]

end SingleControl.Reflection
