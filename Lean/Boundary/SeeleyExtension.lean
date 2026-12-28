module
public import Boundary.SeeleySeries
public import Boundary.SeeleyWeights
public import Boundary.SeeleyShift
public import Boundary.FlatGlue
public import Boundary.SeeleyFamily
public import Boundary.SeeleyChart

/-!
# Smooth extension through a wall point

The two partial derivatives of the reflected sum have the same form as
the sum itself. The normal derivative increases the moment index by one.
The moment identity gives continuity at every index, so the derivative
on either side has the same continuous extension. Iterating this argument
gives one smooth extension at all orders.
-/

@[expose] public noncomputable section
namespace LocalizedBoundary
open Set Spatial Filter
open scoped Topology ContDiff
namespace Seeley

variable {a : ℕ → ℝ} {S : Set (Plane → ℝ)} {f g h : Plane → ℝ}

theorem Weights.deriv (ha : Weights a) (hr : Regular S)
    (hf : f ∈ S) (hg : g ∈ S) (hh : h ∈ S)
    (hd : ∀ x : Plane, x.1 < 0 → HasFDerivAt f (row (g x) (h x)) x)
    (k : ℕ) (x : Plane) :
    HasFDerivAt (extend a k f) (row (extend a (k+1) g x) (extend a k h x)) x := by
  refine across_line (ha.continuous hr hf k)
    (((ha.continuous hr hg (k+1)).smul continuous_const).add
      ((ha.continuous hr hh k).smul continuous_const)) ?_ x
  intro y hy
  rcases lt_or_gt_of_ne hy with hneg | hpos
  · have he : extend a k f =ᶠ[𝓝 y] f := by
      filter_upwards [continuous_fst.continuousAt.eventually (gt_mem_nhds hneg)] with w hw
      exact ite_eq_left (le_of_lt hw)
    change HasFDerivAt _ (row (extend a (k+1) g y) (extend a k h y)) y
    rw [show extend a (k+1) g y = g y from ite_eq_left hneg.le,
      show extend a k h y = h y from ite_eq_left hneg.le]
    exact (hd y hneg).congr_of_eventuallyEq he
  · exact ha.positive_deriv hr hf hg hh hd k y hpos

theorem Weights.smooth (ha : Weights a) (hr : Regular S) (hf : f ∈ S)
    (k : ℕ) : ContDiff ℝ ∞ (extend a k f) := by
  apply contDiff_infty.mpr
  intro n
  induction n generalizing f k with
  | zero => simpa only [Nat.cast_zero,contDiff_zero] using ha.continuous hr hf k
  | succ n ih =>
    obtain ⟨g,hg,h,hh,hd⟩ := hr.diff f hf
    have ht := ha.deriv hr hf hg hh hd k
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv]
    refine ⟨fun x => (ht x).differentiableAt,by simp,?_⟩
    have e : fderiv ℝ (extend a k f) =
        fun x => row (extend a (k+1) g x) (extend a k h x) :=
      funext fun x => (ht x).fderiv
    rw [e]
    exact ((ih hg (k+1)).smul contDiff_const).add ((ih hh k).smul contDiff_const)

theorem half_extension (hr : Regular S) (hf : f ∈ S) :
    ∃ u : Plane → ℝ, ContDiff ℝ ∞ u ∧ ∀ x : Plane, x.1 ≤ 0 → u x = f x := by
  obtain ⟨a,ha⟩ := positive_weights
  exact ⟨extend a 0 f,(weights_of_positive ha).smooth hr hf 0,fun _ hx => ite_eq_left hx⟩

end Seeley

theorem Domain.local_smooth_extension {Ω Γ : Set Plane} (h : Domain Ω Γ) :
    LocalSmoothExtension Ω := by
  intro p hp z hz
  obtain ⟨F,B,U,χ,hF,hB,ho,hm,hχ,hk,hs,he⟩ := h.seeley_chart hz
  obtain ⟨S,hr,hf⟩ := Seeley.localized h.isOpen hp ho hB hm hχ hk hs
  obtain ⟨u,hu,hu'⟩ := Seeley.half_extension hr hf
  refine ⟨u ∘ F,?_⟩
  filter_upwards [he] with y hy
  refine ⟨(hu.comp hF).contDiffAt,fun h' => ?_⟩
  obtain ⟨h₁,h₂,h₃⟩ := hy h'
  rw [Function.comp_apply,hu' _ h₁.le,h₂,h₃,one_mul]

end LocalizedBoundary
