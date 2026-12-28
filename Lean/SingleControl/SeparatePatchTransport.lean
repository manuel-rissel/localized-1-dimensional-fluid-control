module
public import SingleControl.SeparateCollarChart
public import FlowAnalysis.PlanarHarmonic
import Mathlib.Tactic.LinearCombination

/-! # Transport of Cartesian derivatives and wall jets under the arc motion -/

@[expose] public noncomputable section
namespace SingleControl.Separate
open Set Filter LocalizedBoundary LocalizedBoundary.Spatial Planar.ArcControl
open FlowAnalysis.PlanarHarmonic SingleControl.Rigidity
open scoped Topology ContDiff

variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p : Densities c}
    {a b d r : ℝ} {R : Rigid} {f : Plane → ℝ}

/-- The linear part of the motion in the physical, product-norm plane. -/
def rotation (R : Rigid) : Plane →L[ℝ] Plane where
  toFun := R.linear
  map_add' := by
    intro x y
    ext <;> simp [Rigid.linear] <;> ring
  map_smul' := by
    intro t x
    ext <;> simp [Rigid.linear] <;> ring
  cont := by unfold Rigid.linear; fun_prop

theorem rigid_derivative (R : Rigid) (x : Plane) : HasFDerivAt R.act (rotation R) x :=
  (rotation R).hasFDerivAt.add_const R.p

/-- Second derivatives transform bilinearly. The translation has no effect. -/
theorem rigid_hessian (R : Rigid) (hf : ContDiff ℝ ∞ f) (x v w : Plane) :
    fderiv ℝ (fderiv ℝ (f ∘ R.act)) x v w =
      fderiv ℝ (fderiv ℝ f) (R.act x) (R.linear v) (R.linear w) := by
  have h : ContDiff ℝ ∞ (fun z => f (z + R.p)) :=
    hf.comp (contDiff_id.add contDiff_const)
  have he := (rotation R).iteratedFDeriv_comp_right h x (i := 2) (by simp)
  rw [iteratedFDeriv_comp_add_right] at he
  change iteratedFDeriv ℝ 2 (f ∘ R.act) x = _ at he
  have hh := congrArg (fun A : Plane [×2]→L[ℝ] ℝ => A ![v,w]) he
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,iteratedFDeriv_two_apply] at hh
  exact hh

theorem rotation_trace (R : Rigid) (B : Plane →L[ℝ] Plane →L[ℝ] ℝ) :
    B (R.linear (1,0)) (R.linear (1,0)) + B (R.linear (0,1)) (R.linear (0,1)) =
      B (1,0) (1,0) + B (0,1) (0,1) := by
  have expand (v : Plane) :
      B v v = v.1 * (v.1 * B (1,0) (1,0) + v.2 * B (1,0) (0,1)) +
        v.2 * (v.1 * B (0,1) (1,0) + v.2 * B (0,1) (0,1)) := by
    have hv : v = v.1 • ((1,0) : Plane) + v.2 • ((0,1) : Plane) := by
      ext <;> simp
    conv_lhs => rw [hv]
    simp only [map_add,map_smul,add_apply,smul_apply,smul_eq_mul]
    ring
  rw [expand (R.linear (1,0)),expand (R.linear (0,1))]
  simp only [Rigid.linear]
  linear_combination (B (1,0) (1,0) + B (0,1) (0,1)) * R.unit

/-- Invariance uses the Cartesian Laplacian, without treating the motion
as an isometry for the product maximum norm. -/
theorem rigid_laplacian (R : Rigid) (hf : ContDiff ℝ ∞ f) (x : Plane) :
    coordinateLaplacian (f ∘ R.act) x = coordinateLaplacian f (R.act x) := by
  simp only [coordinateLaplacian,iteratedFDeriv_two_apply,rigid_hessian R hf]
  exact rotation_trace R _

theorem rigid_difference_laplacian (R : Rigid) (hf : ContDiff ℝ ∞ f)
    (hu : ∀ y ∈ Ω, coordinateLaplacian f y = 0)
    (r : ℝ) {x : Plane} (hx : x ∈ Ω ∩ R.act ⁻¹' Ω) :
    coordinateLaplacian (f ∘ R.act - fun z => f z + r) x = 0 := by
  have h₁ : ContDiffAt ℝ 2 (f ∘ R.act) x :=
    (hf.comp R.smooth).contDiffAt.of_le (by simp)
  have h₂ : ContDiffAt ℝ 2 (fun z => f z + r) x :=
    (hf.add contDiff_const).contDiffAt.of_le (by simp)
  have he : coordinateLaplacian (f ∘ R.act - fun z => f z + r) x =
      coordinateLaplacian (f ∘ R.act) x -
        coordinateLaplacian (fun z => f z + r) x := by
    simp only [coordinateLaplacian,iteratedFDeriv_sub_apply h₁ h₂,
      sub_apply]
    ring
  have hc : fderiv ℝ (fun z => f z + r) = fderiv ℝ f := by
    funext z
    exact fderiv_add_const r
  rw [he,rigid_laplacian R hf,hu _ hx.2]
  have hh := hu _ hx.1
  simp only [coordinateLaplacian,iteratedFDeriv_two_apply,hc] at hh ⊢
  exact sub_eq_zero.mpr hh.symm

/-- Differentiating the zero trace supplies the other component of the jet. -/
theorem wall_derivative_zero (hi : Ioo a b ⊆ Ioo 0 c.L) (hf : ContDiff ℝ ∞ f)
    (hv : ∀ s ∈ Ioo a b, f (c.ξ s) = 0) {s : ℝ} (hs : s ∈ Ioo a b)
    (hn : fderiv ℝ f (c.ξ s) ((inlet c).normal s) = 0) :
    fderiv ℝ f (c.ξ s) = 0 := by
  have hd := (hf.differentiable (by simp) (c.ξ s)).hasFDerivAt.comp_hasDerivAt s
    (point_derivative (frenet_inlet c) (hi hs))
  have hz : HasDerivAt (f ∘ c.ξ) 0 s :=
    (hasDerivAt_const s (0:ℝ)).congr_of_eventuallyEq
      ((isOpen_Ioo.eventually_mem hs).mono fun t ht => hv t ht)
  have ht := hd.unique hz
  apply ContinuousLinearMap.ext
  intro v
  have hsplit : v =
      (v.1 * (inlet c).nx s + v.2 * (inlet c).ny s) • (inlet c).normal s +
      (v.2 * (inlet c).nx s - v.1 * (inlet c).ny s) • arcT (inlet c) s := by
    apply Prod.ext
    · simp only [Rigidity.Arc.normal,arcT,Prod.fst_add,Prod.smul_fst,smul_eq_mul]
      linear_combination -v.1 * unit_inlet c (hi hs)
    · simp only [Rigidity.Arc.normal,arcT,Prod.snd_add,Prod.smul_snd,smul_eq_mul]
      linear_combination -v.2 * unit_inlet c (hi hs)
  exact (congrArg (fderiv ℝ f (c.ξ s)) hsplit).trans (by simp [hn,ht])

/-- A constant jump in the trace and equality of outward derivatives
suffice for both zero Cauchy data on the whole translated arc. -/
theorem cauchy_of_traces (hi : Ioo a b ⊆ Ioo 0 c.L)
    (hR : ∀ s ∈ Ioo a b, R.act (c.ξ s) = c.ξ (s+d) ∧
      R.linear ((inlet c).normal s) = (inlet c).normal (s+d))
    (hf : ContDiff ℝ ∞ f)
    (hv : ∀ s ∈ Ioo a b, f (c.ξ (s+d)) = f (c.ξ s) + r)
    (hn : ∀ s ∈ Ioo a b, fderiv ℝ f (c.ξ (s+d)) ((inlet c).normal (s+d)) =
      fderiv ℝ f (c.ξ s) ((inlet c).normal s))
    {s : ℝ} (hs : s ∈ Ioo a b) :
    (f ∘ R.act - fun z => f z + r) (c.ξ s) = 0 ∧
      fderiv ℝ (f ∘ R.act - fun z => f z + r) (c.ξ s) = 0 := by
  have hz (t : ℝ) (ht : t ∈ Ioo a b) :
      (f ∘ R.act - fun z => f z + r) (c.ξ t) = 0 := by
    rw [Pi.sub_apply,Function.comp_apply,(hR t ht).1,hv t ht,sub_self]
  refine ⟨hz s hs,wall_derivative_zero hi
    ((hf.comp R.smooth).sub (hf.add (contDiff_const (c := r)))) hz hs ?_⟩
  rw [fderiv_fun_sub ((hf.comp R.smooth).differentiable (by simp) _)
    ((hf.add (contDiff_const (c := r))).differentiable (by simp) _),
    fderiv_add_const,sub_apply,
    ((hf.differentiable (by simp) _).hasFDerivAt.comp _ (rigid_derivative R _)).fderiv,
    ContinuousLinearMap.comp_apply]
  change fderiv ℝ f (R.act (c.ξ s)) (R.linear ((inlet c).normal s)) - _ = 0
  rw [(hR s hs).1,(hR s hs).2,hn s hs,sub_self]

theorem constant_jump (hi : Ioo a b ⊆ Ioo 0 c.L)
    (hs : ∀ s ∈ Ioo a b, s+d ∈ Ioo 0 c.L)
    (ht : ∀ s ∈ Ioo a b, p.u (s+d) = p.u s)
    (hf : ContDiff ℝ ∞ f) (hdψ : ∀ s ∈ Ioo 0 c.L, deriv (f ∘ c.ξ) s = -p.u s) :
    ∃ r : ℝ, ∀ s ∈ Ioo a b, f (c.ξ (s+d)) = f (c.ξ s) + r := by
  let F := f ∘ c.ξ
  have h (t : ℝ) (ht : t ∈ Ioo 0 c.L) : HasDerivAt F (-p.u t) t := by
    rw [← hdψ t ht]
    exact ((hf.comp c.smooth).differentiable (by simp) t).hasDerivAt
  let w (s : ℝ) := F (s+d) - F s
  have hw (t : ℝ) (ht' : t ∈ Ioo a b) : HasDerivAt w 0 t := by
    have h₁ := (h _ (hs t ht')).comp t ((hasDerivAt_id' t).add_const d)
    have h₂ := h₁.sub (h t (hi ht'))
    rw [ht t ht',mul_one,sub_self] at h₂
    exact h₂
  obtain ⟨r,hr⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun s h => (hw s h).differentiableAt.differentiableWithinAt)
    (fun s h => (hw s h).deriv)
  exact ⟨r,fun s h => sub_eq_iff_eq_add'.mp (hr s h)⟩

end SingleControl.Separate
