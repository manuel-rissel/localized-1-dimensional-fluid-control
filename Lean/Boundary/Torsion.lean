module
public import Boundary.LayerDefs
public import Boundary.InteriorBall
public import Boundary.UnconditionalLifts
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# The torsion function

At a local minimum each of the two coordinate second derivatives is
nonnegative. Hence a function with strictly negative Laplacian has its
minimum on the wall. Apply this twice, first to the torsion function,
then to its difference with a quadratic positive precisely inside the
tangent disc. The latter comparison gives the Hopf estimate.
-/

@[expose] public noncomputable section
namespace LocalizedBoundary
open Spatial Set Filter Metric HalfPlane
open scoped Topology ContDiff InnerProductSpace

private theorem second_nonneg {u : Plane → ℝ} {x : Plane} (hu : ContDiff ℝ ∞ u)
    (hm : IsLocalMin u x) (v : Plane) : 0 ≤ fderiv ℝ (fderiv ℝ u) x v v := by
  let F (t : ℝ) := u (x + t • v)
  have hp (t : ℝ) : HasDerivAt (fun s : ℝ => x + s • v) v t := by
    simpa using ((hasDerivAt_id' t).smul_const v).const_add x
  have hF (t : ℝ) : HasDerivAt F (fderiv ℝ u (x + t • v) v) t :=
    (hu.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t (hp t)
  have hD := (((hu.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x).hasFDerivAt
    |>.comp_hasDerivAt_of_eq 0 (hp 0) (by simp)).clm_apply (hasDerivAt_const 0 v)
  have hsecond : deriv (deriv F) 0 = fderiv ℝ (fderiv ℝ u) x v v := by
    rw [show deriv F = fun t => fderiv ℝ u (x+t•v) v from funext (fun t => (hF t).deriv)]
    simpa only [map_zero,add_zero,Function.comp_def] using hD.deriv
  have hmF : IsLocalMin F 0 := by
    have ht : Tendsto (fun t : ℝ => x + t • v) (𝓝 0) (𝓝 x) := by
      simpa using (hp 0).continuousAt.tendsto
    change ∀ᶠ t in 𝓝 (0:ℝ), F 0 ≤ F t
    simpa [F] using ht.eventually (show ∀ᶠ z in 𝓝 x, u x ≤ u z from hm)
  by_contra! h
  rw [← hsecond] at h
  have hmax := isLocalMax_of_deriv_deriv_neg h hmF.deriv_eq_zero (hF _).continuousAt
  have he : F =ᶠ[𝓝 (0:ℝ)] (fun _ => F 0) := by
    filter_upwards [hmF,hmax] with t h₁ h₂ using le_antisymm h₂ h₁
  rw [he.deriv.deriv_eq] at h
  simp at h

/-- Strict minimum principle on an arbitrary bounded open set. -/
theorem strict_min {Ω : Set Plane} (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {u : Plane → ℝ} (hu : ContDiff ℝ ∞ u) (hw : ∀ x ∈ frontier Ω, 0 ≤ u x)
    (hl : ∀ x ∈ Ω, planarLap u x < 0) : ∀ x ∈ Ω, 0 < u x := by
  have hno (z) (hz : z ∈ Ω) (hm : IsMinOn u (closure Ω) z) : False := by
    have hlm := hm.isLocalMin (mem_of_superset (ho.mem_nhds hz) subset_closure)
    exact (hl z hz).not_ge
      (add_nonneg (second_nonneg hu hlm (1,0)) (second_nonneg hu hlm (0,1)))
  intro x hx
  by_contra! hbad
  obtain ⟨z,hz,hm⟩ := hb.isCompact_closure.exists_isMinOn ⟨x,subset_closure hx⟩
    hu.continuous.continuousOn
  have hzw : z ∈ frontier Ω := by
    rw [ho.frontier_eq]
    exact ⟨hz,fun h => hno z h hm⟩
  exact hno x hx (fun _ hy => (hbad.trans (hw z hzw)).trans (hm hy))

private def barrier (b : ℂ) (r : ℝ) (x : Plane) : ℝ :=
  1/8 * (r^2 - ((x.1 - b.re)^2 + (x.2 - b.im)^2))

private theorem barrier_smooth (b : ℂ) (r : ℝ) : ContDiff ℝ ∞ (barrier b r) := by
  unfold barrier
  fun_prop

private theorem barrier_eq (b : ℂ) (r : ℝ) (x : Plane) :
    barrier b r x = 1/8 * (r^2 - ‖plane.symm x - b‖^2) := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp [barrier,plane,pow_two]

private theorem barrier_first (b : ℂ) (r : ℝ) (x v : Plane) :
    fderiv ℝ (barrier b r) x v =
      -(1/4:ℝ) * ((x.1-b.re)*v.1+(x.2-b.im)*v.2) := by
  have hf := ((hasFDerivAt_fst (𝕜:=ℝ) (p:=x)).sub_const b.re).pow 2
  have hs := ((hasFDerivAt_snd (𝕜:=ℝ) (p:=x)).sub_const b.im).pow 2
  have h := ((hf.add hs).const_sub (r^2)).const_mul ((1:ℝ)/8)
  unfold barrier
  simp only [Pi.add_apply] at h
  rw [h.fderiv]
  simp
  ring

private theorem barrier_second (b : ℂ) (r : ℝ) (x v : Plane) :
    fderiv ℝ (fderiv ℝ (barrier b r)) x v v =
      -(1/4:ℝ) * (v.1*v.1 + v.2*v.2) := by
  have he : fderiv ℝ (fun z => fderiv ℝ (barrier b r) z v) x v =
      fderiv ℝ (fderiv ℝ (barrier b r)) x v v := by
    rw [fderiv_clm_apply (((barrier_smooth b r).fderiv_right (m:=∞)
      (by simp)).differentiable (by simp) x) (differentiableAt_const _)]
    simp
  rw [← he]
  simp_rw [barrier_first]
  have hf := ((hasFDerivAt_fst (𝕜:=ℝ) (p:=x)).sub_const b.re).mul_const v.1
  have hs := ((hasFDerivAt_snd (𝕜:=ℝ) (p:=x)).sub_const b.im).mul_const v.2
  have h := (hf.add hs).const_mul (-(1/4:ℝ))
  simp only [Pi.add_apply] at h
  rw [h.fderiv]
  simp
  ring

private theorem barrier_lap (b : ℂ) (r : ℝ) (x : Plane) :
    planarLap (barrier b r) x = -(1/2:ℝ) := by
  norm_num [planarLap,barrier_second]

theorem lap_difference {u q : Plane → ℝ} (hu : ContDiff ℝ ∞ u)
    (hq : ContDiff ℝ ∞ q) (x : Plane) :
    planarLap (u - q) x = planarLap u x - planarLap q x := by
  have he : fderiv ℝ (u - q) = fderiv ℝ u - fderiv ℝ q := by
    funext z
    exact ((hu.differentiable (by simp) z).hasFDerivAt.sub
      (hq.differentiable (by simp) z).hasFDerivAt).fderiv
  have hd := (((hu.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x).hasFDerivAt.sub
    ((hq.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x).hasFDerivAt).fderiv
  simp only [planarLap,he,hd,sub_apply,sub_add_sub_comm]

variable {Ω Γ : Set Plane}

/-- A tangent disc of radius r gives a lower bound r/4 on the magnitude
of the wall gradient. We use half the torsion function of this disc so
that the comparison is strict. -/
theorem Domain.torsion_hopf (h : Domain Ω Γ) {u : Plane → ℝ} (hu : ContDiff ℝ ∞ u)
    (hw : ∀ x ∈ frontier Ω, u x = 0) (hl : ∀ x ∈ Ω, planarLap u x = -1)
    {x : Plane} (hx : x ∈ frontier Ω) {b : ℂ} (hr : 0 < ‖plane.symm x - b‖)
    (hb : ball b ‖plane.symm x - b‖ ⊆ plane.symm '' Ω) :
    ‖plane.symm x - b‖ / 4 ≤ ‖gradient u x‖ := by
  let r := ‖plane.symm x - b‖
  let q := barrier b r
  have hq : ContDiff ℝ ∞ q := barrier_smooth b r
  have hdisk (z : Plane) (hz : ‖plane.symm z - b‖ < r) : z ∈ Ω := by
    obtain ⟨w,hw',he⟩ := hb (show plane.symm z ∈ ball b r by rwa [mem_ball,dist_eq_norm])
    exact plane.symm.injective he ▸ hw'
  have hcomp : ∀ z ∈ Ω, 0 < (u-q) z := by
    apply strict_min h.isOpen h.bounded (u := u - q) (hu.sub hq)
    · intro z hz
      have hn : r ≤ ‖plane.symm z - b‖ := by
        rw [h.isOpen.frontier_eq] at hz
        exact le_of_not_gt (fun ht => hz.2 (hdisk z ht))
      rw [Pi.sub_apply,hw z hz,sub_nonneg]
      rw [show q = barrier b r from rfl,barrier_eq]
      exact mul_nonpos_of_nonneg_of_nonpos (by norm_num)
        (sub_nonpos.mpr (pow_le_pow_left₀ hr.le hn 2))
    · intro z hz
      rw [lap_difference hu hq,hl z hz,barrier_lap]
      norm_num
  let v := plane b - x
  have hseg (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) : x + t • v ∈ Ω := by
    apply hdisk
    have he : plane.symm (x + t • v) - b = (1-t) • (plane.symm x - b) := by
      unfold v
      rw [map_add,map_smul,map_sub,plane.symm_apply_apply]
      module
    rw [he,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ht.2.le)]
    exact mul_lt_of_lt_one_left hr (sub_lt_self _ ht.1)
  have hzero : (u-q) x = 0 := by
    simp [hw x hx,q,barrier_eq,r]
  have hder : fderiv ℝ q x v ≤ fderiv ℝ u x v := by
    have hp : HasDerivAt (fun s : ℝ => x + s • v) v 0 := by
      simpa using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x
    have hd := ((hu.differentiable (by simp) x).hasFDerivAt.sub
      (hq.differentiable (by simp) x).hasFDerivAt).comp_hasDerivAt_of_eq 0 hp (by simp)
    apply sub_nonneg.mp
    apply ge_of_tendsto hd.tendsto_slope_zero_right
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ)<1)] with t ht
    simp only [Function.comp_apply,zero_add,zero_smul,add_zero,hzero,sub_zero,smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr ht.1.le) (hcomp _ (hseg t ht)).le
  have hdq : fderiv ℝ q x v = r/4 * r := by
    rw [show q = barrier b r from rfl,barrier_first,show r/4*r = r^2/4 by ring]
    unfold r
    rw [Complex.sq_norm,Complex.normSq_apply]
    simp [v,plane]
    ring
  have hv : ‖vector v‖ = r := by
    apply (sq_eq_sq₀ (norm_nonneg _) hr.le).mp
    rw [Complex.sq_norm,Complex.normSq_apply]
    simp [PiLp.norm_sq_eq_of_L2,Fin.sum_univ_two,vector,v,plane]
    ring
  have hdu : fderiv ℝ u x v = ⟪gradient u x,vector v⟫_ℝ := by
    rw [← PotentialData.deriv_pair]
    simp [PiLp.inner_apply,Fin.sum_univ_two,Transit.dot,vector,mul_comm]
  rw [hdq,hdu] at hder
  apply le_of_mul_le_mul_right _ hr
  exact hder.trans (by simpa only [hv] using real_inner_le_norm (gradient u x) (vector v))

/-- The zero-Dirichlet solution of Δu = −1 is positive in the fluid and
has nonzero gradient along its entire wall. -/
theorem Domain.torsion (h : Domain Ω Γ) :
    ∃ u : Plane → ℝ, ContDiff ℝ ∞ u ∧ (∀ x ∈ frontier Ω, u x = 0) ∧
      (∀ x ∈ Ω, planarLap u x = -1) ∧ (∀ x ∈ Ω, 0 < u x) ∧
      (∀ x ∈ frontier Ω, gradient u x ≠ 0) := by
  obtain ⟨u,hu,hw,hl⟩ := h.smooth_poisson_solution (fun _ => -1) contDiff_const
  refine ⟨u,hu,hw,hl,strict_min h.isOpen h.bounded hu (fun z hz => (hw z hz).ge) ?_,?_⟩
  · intro z hz
    rw [planarLap,hl z hz]
    norm_num
  · intro x hx
    obtain ⟨b,hr,hb⟩ := h.interiorBall hx
    exact norm_pos_iff.mp ((div_pos hr (by norm_num : (0:ℝ) < 4)).trans_le
      (h.torsion_hopf hu hw hl hx hr hb))

end LocalizedBoundary
