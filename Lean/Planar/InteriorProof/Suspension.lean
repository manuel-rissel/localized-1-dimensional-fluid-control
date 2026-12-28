module

public import Planar.InteriorProof.OrbitReturn
public import Planar.InteriorProof.SmoothFlow
public import Boundary.SmoothCutoff

/-! # Compactly supported Euler velocities in space-time

Adapted under Apache-2.0. See NOTICE for attribution.
The support calculation uses projection onto the spatial factor.
-/

@[expose] public noncomputable section
namespace Planar.Interior.Passage
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane}
set_option maxHeartbeats 1500000

open SmoothFlow
open scoped NNReal

private theorem smooth_lipschitz {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    ∃ K : ℝ≥0, LipschitzWith K f := by
  obtain ⟨K,hK⟩ := (hc.fderiv ℝ).exists_bound_of_continuous (hf.continuous_fderiv (by simp))
  refine ⟨K.toNNReal, lipschitzWith_of_nnnorm_fderiv_le (hf.differentiable (by simp)) ?_⟩
  intro x
  exact NNReal.coe_le_coe.mp ((hK x).trans (Real.le_coe_toNNReal _))

theorem constant_plus_compact {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (b : E) :
    ∃ Z : SmoothFlow.VectorField E, Z.value = fun x => b + f x := by
  obtain ⟨M,hM⟩ := hc.exists_bound_of_continuous hf.continuous
  obtain ⟨K,hK⟩ := smooth_lipschitz hf hc
  obtain ⟨L,hL⟩ := smooth_lipschitz (hf.fderiv_right (m := ∞) (by simp)) (hc.fderiv ℝ)
  refine ⟨⟨fun x => b + f x,contDiff_const.add hf,(‖b‖+M).toNNReal,K,L,?_,?_,?_⟩,rfl⟩
  · intro x
    exact (norm_add_le _ _).trans
      ((add_le_add le_rfl (hM _)).trans (Real.le_coe_toNNReal _))
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_add_left]
    exact hK.dist_le_mul _ _
  · rwa [show fderiv ℝ (fun x => b + f x) = fderiv ℝ f from funext fun _ => fderiv_const_add _]

/-- Extend a time-dependent velocity as the autonomous field (1,V) in
space-time. The cutoff leaves the closed space-time cylinder unchanged. -/
theorem suspension (dom : Domain Ω Γ) (S : ℝ) {V : ℝ → Plane → Plane}
    (hv : ContDiff ℝ ∞ (Function.uncurry V))
    (ho : ∀ t x, x ∉ Ω → V t x = 0) :
    ∃ Z : SmoothFlow.VectorField (ℝ × Plane),
      (∀ p, (Z.value p).1 = 1) ∧
      (∀ t x, x ∉ Ω → Z.value (t,x) = (1,0)) ∧
      ∀ t ∈ Icc 0 S, ∀ x ∈ Ω, (Z.value (t,x)).2 = V t x := by
  let I := Icc 0 S ×ˢ closure Ω
  have hi : IsCompact I := isCompact_Icc.prod dom.bounded.isCompact_closure
  obtain ⟨χ,hχ,hc,_,he,_⟩ := smooth_restriction hi isOpen_univ (subset_univ _)
    (f := fun _ => (1:ℝ)) contDiffOn_const
  let f := fun p : ℝ × Plane => χ p • ((0:ℝ), V p.1 p.2)
  have hf : ContDiff ℝ ∞ f := hχ.smul (contDiff_const.prodMk hv)
  have hcf : HasCompactSupport f :=
    hc.smul_right (f' := fun p : ℝ × Plane => ((0:ℝ), V p.1 p.2))
  obtain ⟨Z,hZ⟩ := constant_plus_compact hf hcf (1,0)
  refine ⟨Z,fun p => ?_,fun t x hx => ?_,fun t ht x hx => ?_⟩
  · simp [hZ,f]
  · simp [hZ,f,ho t x hx]
  · have h : χ (t,x) = 1 := he (show (t,x) ∈ I from ⟨ht,subset_closure hx⟩)
    simp [hZ,f,h]

variable {Z : SmoothFlow.VectorField (ℝ × Plane)}

theorem flow_clock (hz : ∀ p, (Z.value p).1 = 1) (s t : ℝ) (x : Plane) :
    (flow Z s (t,x)).1 = s + t := by
  let f := fun u => (flow Z u (t,x)).1 - u
  have hd (u) : HasDerivAt f 0 u := by
    have h := (ContinuousLinearMap.fst ℝ ℝ Plane).hasFDerivAt.comp_hasDerivAt u
      (flow_hasDerivAt Z u (t,x))
    change HasDerivAt (fun r => (flow Z r (t,x)).1) (Z.value _).1 u at h
    rw [hz] at h
    have hh := h.sub (hasDerivAt_id' u)
    rw [sub_self] at hh
    exact hh
  have he := is_const_of_deriv_eq_zero (fun u => (hd u).differentiableAt) (fun u => (hd u).deriv) s 0
  simp only [f,flow_zero,sub_zero] at he
  exact sub_eq_iff_eq_add'.mp he

theorem flow_exterior (ho : ∀ t x, x ∉ Ω → Z.value (t,x) = (1,0))
    (s t : ℝ) {x : Plane} (hx : x ∉ Ω) :
    flow Z s (t,x) = (s+t,x) := by
  have h (r) : HasDerivAt (fun a => (a+t,x)) (Z.value (r+t,x)) r := by
    rw [ho _ _ hx]
    exact ((hasDerivAt_id' r).add_const t).prodMk (hasDerivAt_const _ _)
  exact congrFun (FlowAnalysis.BoundedLipschitzFlow.solution_unique _ _ Z.value_lipschitz
    (fun r => flow_hasDerivAt Z r (t,x)) h (t₀ := 0) (by rw [flow_zero,zero_add])) s

end Planar.Interior.Passage
