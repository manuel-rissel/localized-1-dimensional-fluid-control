module

public import Planar.Linearised.WallBoundsCurve

/-! # Joint smoothness at the time endpoints and the wall

Use the time derivative in the uniform norm on the closure and the
spatial derivative of one smooth representative at the fixed time.
This proves the joint derivative relative to the closed slab, even
at a corner. Repeating the argument gives all orders.
-/

@[expose] public noncomputable section
namespace Planar.Linearised.Wall.Sobolev
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff Topology
set_option maxHeartbeats 700000

variable {Ω Γ : Set Plane} {dom : Domain Ω Γ} {S : ℝ}
local notation "μΩ" => volume.restrict Ω

theorem joint_evaluation {u : ℝ → Smooth} {v : Smooth} {p : ℝ × Plane}
    (ht : HasDerivWithinAt (fun r => ofSmooth dom 2 (u r)) (ofSmooth dom 2 v) (Icc 0 S) p.1) :
    HasFDerivWithinAt (curveValue u)
      (v.val p.2 • ContinuousLinearMap.fst ℝ ℝ Plane +
        (fderiv ℝ (u p.1).val p.2).comp (ContinuousLinearMap.snd ℝ ℝ Plane))
      (Icc 0 S ×ˢ closure Ω) p := by
  let I := Icc 0 S ×ˢ closure Ω
  let A := fderiv ℝ (u p.1).val p.2
  have hd := (values dom).hasFDerivAt.comp_hasDerivWithinAt p.1 ht
  have htime := hd.hasFDerivWithinAt.comp p hasFDerivWithinAt_fst
    (show MapsTo Prod.fst I (Icc 0 S) from fun _ hy => hy.1)
  have hx := ((smooth (u p.1)).differentiable (by simp) p.2).hasFDerivAt
  have hspace := (hx.comp p hasFDerivAt_snd).hasFDerivWithinAt (s := I)
  have hc : Continuous (fun y : ℝ × Plane => v.val y.2) :=
    (smooth v).continuous.comp continuous_snd
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have he : 0 < ε / 3 := by positivity
  have hsmall := hc.continuousWithinAt (s := I) (x := p) |>.tendsto
  filter_upwards [htime.isLittleO.bound he, hspace.isLittleO.bound he,
    hsmall.eventually (Metric.ball_mem_nhds _ he), self_mem_nhdsWithin]
    with y ht' hx' hd' hy
  let z : WallData.region dom := ⟨y.2,hy.2⟩
  have hb := ((values dom (ofSmooth dom 2 (u y.1)) - values dom (ofSmooth dom 2 (u p.1)) -
    (y.1-p.1) • values dom (ofSmooth dom 2 v)).norm_coe_le_norm z).trans ht'
  rw [values_smooth,values_smooth,values_smooth] at hb
  change ‖curveValue u y - (u p.1).val y.2 - (y.1-p.1) * v.val y.2‖ ≤
    ε / 3 * ‖y-p‖ at hb
  change ‖(u p.1).val y.2 - curveValue u p - A (y.2-p.2)‖ ≤ ε / 3 * ‖y-p‖ at hx'
  have herr : ‖(v.val y.2 - v.val p.2) * (y.1-p.1)‖ ≤ ε / 3 * ‖y-p‖ := by
    rw [norm_mul]
    exact mul_le_mul (by rw [← dist_eq_norm]; exact (Metric.mem_ball.mp hd').le)
      (norm_fst_le (y-p)) (norm_nonneg _) he.le
  change ‖curveValue u y - curveValue u p -
    (v.val p.2 * (y.1-p.1) + A (y.2-p.2))‖ ≤ ε * ‖y-p‖
  simp only [Real.norm_eq_abs, abs_le] at hb hx' herr ⊢
  constructor <;> linarith

private def X₀ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
  (ContinuousLinearMap.snd ℝ ℝ Plane)
private def X₁ := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
  (ContinuousLinearMap.snd ℝ ℝ Plane)

private theorem split (A : Plane →L[ℝ] ℝ) :
    A.comp (ContinuousLinearMap.snd ℝ ℝ Plane) = A (1,0) • X₀ + A (0,1) • X₁ := by
  apply ContinuousLinearMap.ext
  intro p
  change A p.2 = A (1,0) * p.2.1 + A (0,1) * p.2.2
  have hp : p.2.1 • ((1,0) : Plane) + p.2.2 • ((0,1) : Plane) = p.2 := by
    ext <;> simp
  simpa only [map_add, map_smul, smul_eq_mul, mul_comm] using (congrArg A hp).symm

variable {u : ℝ → Smooth}

private theorem joint_order (n : ℕ) (hS : 0 < S) (h : SmoothCurve dom S u) :
    ContDiffOn ℝ n (curveValue u) (Icc 0 S ×ˢ closure Ω) := by
  induction n generalizing u with
  | zero => simpa only [Nat.cast_zero,contDiffOn_zero] using h.continuous
  | succ n ih =>
    obtain ⟨v,hv,hd⟩ := h.time hS
    let D := fun p => curveValue v p • ContinuousLinearMap.fst ℝ ℝ Plane +
      (curveValue (fun t => differentiate (1,0) (u t)) p • X₀ +
       curveValue (fun t => differentiate (0,1) (u t)) p • X₁)
    rw [Nat.cast_succ,contDiffOn_succ_iff_hasFDerivWithinAt (by simp)]
    intro p hp
    refine ⟨Icc 0 S ×ˢ closure Ω,by rw [insert_eq_of_mem hp]; exact self_mem_nhdsWithin,
      by simp,D,?_,?_⟩
    · intro y hy
      have he := joint_evaluation (u := u) (p := y) (hd y.1 hy.1 2)
      rw [split] at he
      exact he
    · exact ((ih hv).smul contDiffOn_const).add
        (((ih (h.partial (1,0))).smul contDiffOn_const).add
          ((ih (h.partial (0,1))).smul contDiffOn_const))

theorem SmoothCurve.joint (h : SmoothCurve dom S u) :
    ContDiffOn ℝ ∞ (curveValue u) (Icc 0 S ×ˢ closure Ω) := by
  by_cases hS : 0 < S
  · exact contDiffOn_infty.mpr fun n => joint_order n hS h
  · apply ((smooth (u 0)).comp contDiff_snd).contDiffOn.congr
    intro p hp
    have he : p.1 = 0 := le_antisymm (hp.1.2.trans (le_of_not_gt hS)) hp.1.1
    simp only [curveValue,he,Function.comp_apply]

theorem reconstruct_smooth (dom : Domain Ω Γ) (w : ℝ → Scalar Ω)
    (hw : ∀ m, ∃ v : ℝ → State dom m, ContDiffOn ℝ ∞ v (Icc 0 S) ∧
      ∀ t ∈ Icc 0 S, scalar dom m (v t) = w t) :
    ∃ f : ℝ → Plane → ℝ, (∀ t ∈ Icc 0 S, ⇑(w t) =ᵐ[μΩ] f t) ∧
      ContDiffOn ℝ ∞ (Function.uncurry f) (Icc 0 S ×ˢ closure Ω) := by
  obtain ⟨u,hu,he⟩ := smooth_curve dom w hw
  exact ⟨fun t => (u t).val,he,hu.joint⟩

end Planar.Linearised.Wall.Sobolev
