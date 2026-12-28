module
public import Boundary.BarrierFlux
public import Boundary.TubeEquation
public import Boundary.TubeData
public import Boundary.TubeTime
public import Boundary.TubeSign

/-!
# Comparison on a moving tube

Outside the tube the exponential dominates the global scalar bound.
Thus positive excess is confined to the tube, precisely where the
moving profile has a nonnegative residual. The weak comparison principle
gives exponential decay on the inner half of the terminal section.
-/

@[expose] public noncomputable section
namespace LocalizedBoundary
open Set Spatial MeasureTheory Filter
open scoped InnerProductSpace

variable {Ω Γ : Set Plane} {κ S : ℝ} {D : ℝ → Scalar Ω →L[ℝ] H Ω}
  {u : ℝ → Scalar Ω} {W : ℝ → H Ω} {f : ℝ → Plane → ℝ}
local notation "τ" => volume.restrict (Icc (0 : ℝ) S)

private theorem below_cap {η M r a : ℝ} {z : Vec} {x : Plane}
    (hk : 0 < κ) (hη : 0 ≤ η) (hM : 0 ≤ M) (hr : 0 ≤ r)
    (ha : a ≤ M) (hi : ‖vector x-z‖ < r → a ≤ η) :
    a ≤ tubeCap κ η M z r x := by
  rcases lt_or_ge ‖vector x-z‖ r with h | h
  · exact (hi h).trans (le_add_of_nonneg_right (mul_nonneg hM (Real.exp_pos _).le))
  · exact ha.trans ((le_add_of_nonneg_left hη).trans (tube_outside hk hM hr h))

private theorem cap_graph {η M r : ℝ} {z : Vec} {Q : Scalar Ω} {G : H Ω}
    (hq : ∀ᵐ x ∂volume.restrict Ω, Q x = tubeCap κ η M z r x)
    (hg : ∀ᵐ x ∂volume.restrict Ω, G x = gradient (tubeCap κ η M z r) x) :
    LiftGraph Q G (tubeCap κ η M z r) := by
  refine ⟨tubeCap_smooth _ _ _ _ _, 0, 0, ⟨fun _ => 0, tendsto_const_nhds, by simp⟩, ?_, ?_⟩
  · filter_upwards [hq, Lp.coeFn_zero ℝ 2 (volume.restrict Ω)] with x hx he
    rw [hx, he, Pi.zero_apply, zero_add]
  · filter_upwards [hg, Lp.coeFn_zero Vec 2 (volume.restrict Ω)] with x hx he
    rw [hx, he, Pi.zero_apply, zero_add]

/-- A scalar initially small in a ball and small on the part of the wall
met by the moving ball stays small in the inner half of the final ball. -/
theorem WallPath.tube_upper (p : WallPath κ S D u W f) (dom : Domain Ω Γ)
    (hk : 0 < κ) (hS : 0 ≤ S) {η M L : ℝ} (hη : 0 ≤ η) (hM : 0 ≤ M) (hL : 0 ≤ L)
    {z v : ℝ → Vec} {r e : ℝ → ℝ}
    (hz : AbsolutelyContinuousOnInterval z 0 S) (hv : MemLp v 2 τ)
    (hz' : ∀ᵐ t ∂τ, HasDerivAt z (v t) t)
    (hr : AbsolutelyContinuousOnInterval r 0 S) (he : MemLp e 2 τ)
    (he0 : ∀ᵐ t ∂τ, 0 ≤ e t)
    (hr' : ∀ᵐ t ∂τ, HasDerivAt r (-(3+L)*r t-e t) t)
    (hr0 : ∀ t ∈ Icc 0 S, 0 ≤ r t ∧ 2*κ ≤ (r t)^2)
    (hd : ∀ᵐ t ∂τ, ∃ U : H Ω,
      (∀ q : Scalar Ω, ∀ᵐ x ∂volume.restrict Ω, D t q x = q x • U x) ∧
      ∀ᵐ x ∂volume.restrict Ω, ‖U x-v t‖ ≤ L*‖vector x-z t‖+e t)
    (hu : ∀ t ∈ Icc 0 S, ∀ᵐ x ∂volume.restrict Ω, u t x ≤ M)
    (hi : ∀ᵐ x ∂volume.restrict Ω, ‖vector x-z 0‖ < r 0 → u 0 x ≤ η)
    (hb : ∀ t ∈ Icc 0 S, ∀ x ∈ frontier Ω, f t x ≤ M ∧
      (‖vector x-z t‖ < r t → f t x ≤ η)) :
    ∀ᵐ x ∂volume.restrict Ω, ‖vector x-z S‖ ≤ r S/2 →
      u S x ≤ η + M * Real.exp (-(3/4)*(r S)^2/κ) := by
  let d (t : ℝ) := -(3+L)*r t-e t
  have hzc : ContinuousOn z (Icc 0 S) := by simpa only [uIcc_of_le hS] using hz.continuousOn
  have hrc : ContinuousOn r (Icc 0 S) := by simpa only [uIcc_of_le hS] using hr.continuousOn
  have hrm : MemLp r 2 τ :=
    (memLp_two_iff_integrable_sq_norm (hrc.aestronglyMeasurable measurableSet_Icc)).mpr
      (hrc.norm.pow 2).integrableOn_Icc
  have hdm : MemLp d 2 τ := (hrm.const_mul (-(3+L))).sub he
  obtain ⟨Q, G, J, A, hQ, hG, hJ, hA, hdata⟩ := tube_data dom.bounded κ η M hzc hrc hv hdm
  have hgm : MemLp G 2 τ :=
    (memLp_two_iff_integrable_sq_norm (hG.aestronglyMeasurable measurableSet_Icc)).mpr
      (hG.norm.pow 2).integrableOn_Icc
  have htime (t : ℝ) (ht : t ∈ Icc 0 S) : Q t - Q 0 = ∫ s in (0 : ℝ)..t, A s := by
    refine tube_time (κ := κ) (η := η) (M := M) (d := d) hS hz hr hz' hr'
      (fun s hs => (hdata s hs).mono fun _ h => h.1) ?_ hA ht
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    exact (hdata s hs).mono fun _ h => h.2.2.2
  obtain ⟨R, hR, heq, hres⟩ := tube_equation dom p.bound p.drift hQ hG hJ hA hdata htime
  have h₀ : (0 : ℝ) ∈ Icc 0 S := left_mem_Icc.mpr hS
  have h₁ : S ∈ Icc 0 S := right_mem_Icc.mpr hS
  have hbar : ∀ᵐ x ∂volume.restrict Ω, u S x ≤ Q S x := by
    refine p.barrier (g := fun t => tubeCap κ η M (z t) (r t)) dom hk.le hS
      hQ hgm hR ?_ heq ?_ ?_ ?_
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      exact cap_graph ((hdata t ht).mono fun _ h => h.1) ((hdata t ht).mono fun _ h => h.2.1)
    · filter_upwards [hdata 0 h₀, hu 0 h₀, hi] with x hx hux hix
      rw [hx.1]
      exact below_cap hk hη hM (hr0 0 h₀).1 hux hix
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      intro x hx
      exact below_cap hk hη hM (hr0 t ht).1 (hb t ht x hx).1 (hb t ht x hx).2
    · filter_upwards [ae_restrict_mem measurableSet_Icc, hd, hres, he0] with t ht h hR' he'
      obtain ⟨U, hU, hvel⟩ := h
      obtain ⟨hpos, hrad⟩ := hr0 t ht
      filter_upwards [hdata t ht, hR' U hU, hvel, hu t ht] with x hx hRx hvelx hu'
      intro hex
      have hin : ‖vector x-z t‖ ≤ r t := by
        by_contra! hout
        rw [hx.1] at hex
        exact hex.not_ge (hu'.trans ((le_add_of_nonneg_left hη).trans
          (tube_outside hk hM hpos hout.le)))
      rw [hRx, hx.2.2.2, hx.2.1, hx.2.2.1]
      exact tube_sign hk hM hL he' hpos rfl hrad hvelx hin
  filter_upwards [hbar, hdata S h₁] with x hx hval
  intro hin
  rw [hval.1] at hx
  exact hx.trans (tube_inside hk hM (hr0 S h₁).1 hin)

end LocalizedBoundary
