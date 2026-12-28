module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.DiskControl.Radial

/-! # Solving the radial equation with an annular source -/

@[expose] public noncomputable section
namespace Planar.Interior.DiskControl
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane}
set_option maxHeartbeats 1500000

open Shifts
variable {o : Plane} {R : ℝ} {p f g : Plane → ℝ} {dom : Domain Ω Γ}
local notation "μ" => volume.restrict Ω

open FlowAnalysis.TestPrimitive FlowAnalysis.Cutoff

/-- Inverting the radial Laplacian needs no regularity assertion at the
centre. The primitive of an annular function vanishes near zero. -/
theorem inverse {a b : ℝ} {f : ℝ → ℝ} (ha : 0 < a) (hf : ContDiff ℝ ∞ f)
    (hs : Function.support f ⊆ Ioo a b) (c : ℝ) :
    ∃ F : ℝ → ℝ, ContDiff ℝ ∞ F ∧ F c = 0 ∧ radialLap F = fun s => 4 * f s := by
  let G := fun s => primitive a f s / s
  have hg : ContDiff ℝ ∞ G := by
    rw [contDiff_iff_contDiffAt]
    intro s
    by_cases h : s = 0
    · subst s
      apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [gt_mem_nhds ha] with t ht
      simp [G,primitive_eq_zero_left hs ht.le]
    exact (primitive_contDiff hf a).contDiffAt.div contDiffAt_id h
  have he : (fun s : ℝ => s * G s) = primitive a f := by
    funext s
    by_cases h : s = 0
    · simp [h,primitive_eq_zero_left hs ha.le]
    exact mul_div_cancel₀ _ h
  refine ⟨primitive c G,primitive_contDiff hg c,by simp [primitive],?_⟩
  funext s
  have hd := (hasDerivAt_id' s).mul ((hg.differentiable (by simp) s).hasDerivAt)
  change HasDerivAt (fun s => s * G s) (1 * G s + s * deriv G s) s at hd
  rw [he,one_mul] at hd
  rw [radialLap,primitive_deriv hg.continuous,hd.unique (primitive_hasDerivAt hf.continuous a s)]

theorem wall_radius (h : Ω = disk o R) {x : Plane} (hx : x ∈ frontier Ω) :
    Profile.sq (x-o) = R^2 := by
  subst Ω
  have hs : closure (disk o R) ⊆ {x | Profile.sq (x-o) ≤ R^2} :=
    closure_minimal (fun x h => (show Profile.sq (x-o) < R^2 from h).le)
      (isClosed_le (Seed.sq_smooth.continuous.comp (continuous_id.sub continuous_const))
        continuous_const)
  exact le_antisymm (hs hx.1) (not_lt.mp
    (show x ∉ disk o R by simpa [(disk_open o R).interior_eq] using hx.2))

/-- Choose a vorticity with strictly positive mass in a small annulus.
Normalization of the resulting velocity is done later, by the
annihilating functional in energy space. -/
theorem annulus (dom : Domain Ω Γ) (ho : diskAt Ω o) :
    ∃ p : Plane → ℝ, Radial o p ∧ (∀ x ∈ frontier Ω, p x = 0) ∧
      tsupport (planarLap p) ⊆ Ω ∧ 0 < ∫ x, planarLap p x := by
  obtain ⟨R,hR,h⟩ := ho
  change Ω = disk o R at h
  let a := R^2/8
  let b := (R/2)^2
  have ha : 0 < a := by unfold a; positivity
  have hab : a < b := by unfold a b; nlinarith
  have hb : b < R^2 := by unfold b; nlinarith
  let f := fun s => seedCoefficient (R/2) s * seedCoefficient 0 (a-s)
  have hf : ContDiff ℝ ∞ f := (seedCoefficient_contDiff _).mul
    ((seedCoefficient_contDiff _).comp (contDiff_const.sub contDiff_id))
  have hs : Function.support f ⊆ Ioo a b := by
    intro s hs
    constructor
    · by_contra! hle
      exact hs (by simp [f,seedCoefficient_zero (R := 0) (q := a-s) (by linarith)])
    · by_contra! hle
      exact hs (by simp [f,seedCoefficient_zero (R := R/2) hle])
  obtain ⟨F,hF,hc,hl⟩ := inverse ha hf hs (R^2)
  let p := move (F ∘ Profile.sq) o
  have hp : Radial o p := ⟨F,hF,rfl⟩
  have he (x : Plane) : planarLap p x = 4 * f (Profile.sq (x-o)) := by
    unfold p
    rw [lap_formula hF,hl]
    rfl
  have hi : tsupport (planarLap p) ⊆ Ω := by
    have hi : tsupport (planarLap p) ⊆ {x | Profile.sq (x-o) ≤ b} := by
      apply closure_minimal _ (isClosed_le
        (Seed.sq_smooth.continuous.comp (continuous_id.sub continuous_const)) continuous_const)
      intro x hx
      have ht : Profile.sq (x-o) ∈ Function.support f := by
        intro hz
        exact hx (by rw [he,hz,mul_zero])
      exact (hs ht).2.le
    rw [h]
    exact fun _ hx => lt_of_le_of_lt (hi hx) hb
  refine ⟨p,hp,fun x hx => ?_,hi,?_⟩
  · change F (Profile.sq (x-o)) = 0
    rw [wall_radius h hx,hc]
  have hnon (x : Plane) : 0 ≤ planarLap p x := by
    rw [he]
    exact mul_nonneg (by norm_num) (mul_nonneg (seedCoefficient_nonneg _ _)
      (seedCoefficient_nonneg _ _))
  have hn : 0 < planarLap p (o + (Real.sqrt ((a+b)/2),0)) := by
    rw [he,add_sub_cancel_left]
    have hx : Profile.sq (Real.sqrt ((a+b)/2),0) = (a+b)/2 := by
      simp only [Profile.sq,zero_pow (by decide : 2 ≠ 0),add_zero,Real.sq_sqrt (show 0 ≤ (a+b)/2 by linarith)]
    rw [hx]
    exact mul_pos (by norm_num) (mul_pos (seedCoefficient_pos (show (a+b)/2 < b by linarith))
      (seedCoefficient_pos (show a - (a+b)/2 < (0:ℝ)^2 by linarith)))
  exact hp.laplacian.smooth.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
    (Passage.compact_of_inside dom hi) hnon hn.ne'

end Planar.Interior.DiskControl
