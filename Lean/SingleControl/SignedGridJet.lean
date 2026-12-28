module
public import SingleControl.SignedGrid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Uniform derivative bounds at the selected mesh scale -/
@[expose] public noncomputable section
namespace SingleControl.Signed
open Set Filter Metric MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.CollarWave SingleControl.Pulse.Cartesian SingleControl.Cone.Rough
open Planar.ArcControl SingleControl.Separate
open scoped Topology ContDiff
set_option maxHeartbeats 950000

variable {L h u τ l Q s θ t v r M R d T O gain : ℝ} {K K₀ U I : Set ℝ}
    {k n : ℤ} {b φ χ ψ : ℝ → ℝ} {f : Frame L}
    {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p : Densities c} {B : Inlet.Band p t}
    {dom : Domain Ω Γ} {F : Finset (Probe I)} {i j : Inlet.Fibre p t}
    {e : Persistent dom B F U} {q : Window B U u} {a : Aligned f c θ}
    {prep : Calibration.Preparation b}


structure Jet (φ : ℝ → ℝ) (h M : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ φ
  bound : ∀ x, |φ x| ≤ M
  first : ∀ x, |deriv φ x| ≤ M/h
  second : ∀ x, |deriv (deriv φ) x| ≤ M/h^2

theorem Jet.nn (p : Jet φ h M) : 0 ≤ M := (abs_nonneg _).trans (p.bound 0)

theorem periodic_jet (hL : 0 < L) (hs : ContDiff ℝ ∞ φ) (hp : Function.Periodic φ L) :
    ∃ M > 0, Jet φ 1 M := by
  obtain ⟨A,_,ha⟩ := Pulse.Cylinder.periodic_bound hL hs.continuous hp
  obtain ⟨B,_,hb⟩ := Pulse.Cylinder.periodic_bound hL (smooth_deriv hs).continuous (periodic_deriv hp)
  obtain ⟨C,_,hc⟩ := Pulse.Cylinder.periodic_bound hL (smooth_deriv (smooth_deriv hs)).continuous
    (periodic_deriv (periodic_deriv hp))
  refine ⟨max 1 (max A (max B C)),lt_of_lt_of_le zero_lt_one (le_max_left _ _),hs,?_,?_,?_⟩ <;>
    intro x <;> (try simp only [one_pow,div_one]) <;> first
    | exact (ha x).trans (le_max_of_le_right (le_max_left _ _))
    | exact (hb x).trans (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))
    | exact (hc x).trans (le_max_of_le_right (le_max_of_le_right (le_max_right _ _)))

theorem Jet.shrink (p : Jet φ 1 M) (hh : 0 < h) (hl : h ≤ 1) (hm : M ≤ R) :
    Jet φ h R := by
  refine ⟨p.smooth,fun x => (p.bound _).trans hm,?_,?_⟩
  · intro x
    exact (le_div_iff₀ hh).mpr ((mul_le_of_le_one_right (abs_nonneg _) hl).trans
      ((show |deriv φ x| ≤ M by simpa using p.first x).trans hm))
  intro x
  exact (le_div_iff₀ (pow_pos hh 2)).mpr
    ((mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hh.le hl)).trans
      ((show |deriv (deriv φ) x| ≤ M by simpa using p.second x).trans hm))

theorem Jet.diff (p : Jet φ 1 M) (x y : ℝ) : |φ x - φ y| ≤ M * |x-y| := by
  have h := (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun u _ => (p.smooth.differentiable (by simp) u))
    (C := M) (fun u _ => by simpa [Real.norm_eq_abs] using p.first u)
    (mem_univ y) (mem_univ x)
  simpa only [Real.norm_eq_abs] using h

structure ShapeJet (χ : ℝ → ℝ) (τ M : ℝ) : Prop where
  jet : Jet χ 1 M
  support : tsupport χ ⊆ Icc (-τ) τ
  unit : ∀ x, |x| ≤ τ/2 → χ x = 1
  range : ∀ x, χ x ∈ Icc (0:ℝ) 1

theorem grid_shape (ht : 0 < τ) : ∃ χ M, ShapeJet χ τ M := by
  obtain ⟨χ,hs,hr,hc,hu⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤)
    (isOpen_Ioo (a := -τ) (b := τ)) isClosed_Icc
    (show Icc (-(τ/2)) (τ/2) ⊆ Ioo (-τ) τ from fun x hx =>
      ⟨by linarith [hx.1],by linarith [hx.2]⟩)
  have he : tsupport χ ⊆ Icc (-τ) τ := closure_minimal (hc.subset.trans Ioo_subset_Icc_self) isClosed_Icc
  have hh : HasCompactSupport χ := isCompact_Icc.of_isClosed_subset (isClosed_tsupport χ) he
  obtain ⟨A,ha⟩ := hh.deriv.exists_bound_of_continuous (smooth_deriv hs).continuous
  obtain ⟨B,hb⟩ := hh.deriv.deriv.exists_bound_of_continuous (smooth_deriv (smooth_deriv hs)).continuous
  have hl (x : ℝ) := hr (mem_range_self x)
  refine ⟨χ,max 1 (max A B),⟨hs,?_,?_,?_⟩,he,fun x hx => (hu x).mp (abs_le.mp hx),hl⟩
  · intro x; rw [abs_of_nonneg (hl x).1]; exact (hl x).2.trans (le_max_left _ _)
  · intro x; rw [div_one]; exact (ha x).trans (le_max_of_le_right (le_max_left _ _))
  intro x; rw [one_pow,div_one]; exact (hb x).trans (le_max_of_le_right (le_max_right _ _))

end SingleControl.Signed
