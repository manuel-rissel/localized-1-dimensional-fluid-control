module
public import Boundary.PathWindow
public import Boundary.TubeBarrier
public import Boundary.RestrictWall
public import Boundary.WallBound
public import Boundary.EssentialValue

/-!
# Comparison along a path ending at a given point

Start at time zero or at a section disjoint from the domain. A common
bound controls the solution away from the moving ball. Subtract the
target value and compare both signs in the ball. The estimate holds
throughout a neighbourhood of the endpoint up to a null set. Recovering
the essential value makes the exceptional set independent of the path.
-/

@[expose] public noncomputable section
namespace LocalizedBoundary
open Set Spatial MeasureTheory Filter
open scoped Topology

variable {Ω Γ : Set Plane} {κ S : ℝ} {D : ℝ → Scalar Ω →L[ℝ] H Ω}
  {u z : ℝ → Scalar Ω} {W : ℝ → H Ω} {f : ℝ → Plane → ℝ}
local notation "τ" => volume.restrict (Icc (0 : ℝ) S)

private theorem WallPath.tube_abs (p : WallPath κ S D u W f) (dom : Domain Ω Γ)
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
    (hu : ∀ t ∈ Icc 0 S, ∀ᵐ x ∂volume.restrict Ω, |u t x| ≤ M)
    (hi : ∀ᵐ x ∂volume.restrict Ω, ‖vector x-z 0‖ < r 0 → |u 0 x| ≤ η)
    (hb : ∀ t ∈ Icc 0 S, ∀ x ∈ frontier Ω, |f t x| ≤ M ∧
      (‖vector x-z t‖ < r t → |f t x| ≤ η)) :
    ∀ᵐ x ∂volume.restrict Ω, ‖vector x-z S‖ ≤ r S/2 →
      |u S x| ≤ η + M * Real.exp (-(3/4)*(r S)^2/κ) := by
  have upper := p.tube_upper dom hk hS hη hM hL hz hv hz' hr he he0 hr' hr0 hd
    (fun t ht => (hu t ht).mono fun _ h => (le_abs_self _).trans h)
    (hi.mono fun _ h h' => (le_abs_self _).trans (h h'))
    (fun t ht x hx => ⟨(le_abs_self _).trans (hb t ht x hx).1,
      fun h => (le_abs_self _).trans ((hb t ht x hx).2 h)⟩)
  have hneg (t : ℝ) (ht : t ∈ Icc 0 S) : ∀ᵐ x ∂volume.restrict Ω, (-u) t x ≤ M := by
    filter_upwards [hu t ht, Lp.coeFn_neg (u t)] with x hx heq
    rw [Pi.neg_apply, heq, Pi.neg_apply]
    exact (neg_le_abs _).trans hx
  have hstart : ∀ᵐ x ∂volume.restrict Ω, ‖vector x-z 0‖ < r 0 → (-u) 0 x ≤ η := by
    filter_upwards [hi, Lp.coeFn_neg (u 0)] with x hx heq
    rw [Pi.neg_apply, heq, Pi.neg_apply]
    exact fun h => (neg_le_abs _).trans (hx h)
  have lower := p.neg.tube_upper dom hk hS hη hM hL hz hv hz' hr he he0 hr' hr0 hd
    hneg hstart (fun t ht x hx => ⟨(neg_le_abs _).trans (hb t ht x hx).1,
      fun h => (neg_le_abs _).trans ((hb t ht x hx).2 h)⟩)
  filter_upwards [upper, lower, Lp.coeFn_neg (u S)] with x hx hy heq
  rw [Pi.neg_apply, heq, Pi.neg_apply] at hy
  exact fun h => abs_le.mpr ⟨neg_le.mp (hy h), hx h⟩

/-- Pointwise comparison at every point that recovers local essential bounds. -/
theorem WallPath.compare_at (p : WallPath κ S D z W f) (dom : Domain Ω Γ)
    (hk : 0 < κ) {M : ℝ} (hM : 0 ≤ M)
    (hi : ∀ᵐ x ∂volume.restrict Ω, |z 0 x| ≤ M)
    (hb : ∀ t ∈ Icc 0 S, ∀ x ∈ frontier Ω, |f t x| ≤ M) {T : ℝ} (ht : T ∈ Icc 0 S)
    {x : Plane} (hx : ∀ (a b : ℝ) (U : Set Plane), U ∈ 𝓝 x →
      (∀ᵐ y ∂volume.restrict Ω, y ∈ U → |z T y - a| ≤ b) → |z T x - a| ≤ b) :
    ∀ k η decay : ℝ, |k| ≤ M → 0 ≤ η →
      PathWindow D κ T (z 0) f x k η decay → |z T x - k| ≤ η + (2*M)*Real.exp (-decay) := by
  have hfull {t : ℝ} (ht : t ∈ Icc 0 S) : ∀ᵐ y ∂volume.restrict Ω, |z t y| ≤ M :=
    p.bound_abs dom hk.le hi ((ae_restrict_mem measurableSet_Icc).mono hb) ht
  have : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.mpr dom.bounded.measure_lt_top.ne
  intro k η decay hkm hη hw
  obtain ⟨a, L, q, w, v, e, hw⟩ := hw
  obtain ⟨ha, hat, hL, hq, hw, hv, hw', he, he0, hsmall, hscale, hdec, hend,
    hd, hstart, hwall⟩ := hw
  have htime := sub_nonneg.mpr hat
  have hshift (t : ℝ) (h : t ∈ Icc 0 (T-a)) : a+t ∈ Icc 0 S := by
    exact ⟨add_nonneg ha h.1, (by linarith only [h.2, ht.2])⟩
  -- The radius stays between c*q and q throughout the translated interval.
  let c := Real.exp (-((3+L)*(T-a))) / 2
  obtain ⟨hc, _, hr⟩ := tube_radius htime hL
  obtain ⟨r, hr, _, hr0, hrb, hr'⟩ :=
    hr le_rfl htime le_rfl hq (he.integrable (by norm_num)) he0 hsmall
  have hpos : 0 < c * q := mul_pos hc hq
  have hrad (t : ℝ) (h : t ∈ Icc 0 (T-a)) : 0 ≤ r t ∧ 2*κ ≤ r t ^ 2 :=
    ⟨hpos.le.trans (hrb t h).1, hscale.trans (pow_le_pow_left₀ hpos.le (hrb t h).1 2)⟩
  -- Subtraction of a constant keeps the same drift and diffusion.
  let K := Lp.const 2 (volume.restrict Ω) k
  let U := fun t => z (a+t) - K
  have hU (t : ℝ) : ∀ᵐ y ∂volume.restrict Ω, U t y = z (a+t) y - k := by
    filter_upwards [Lp.coeFn_sub (z (a+t)) K, Lp.coeFn_const 2 (volume.restrict Ω) k]
      with y hy hK
    unfold U
    rw [hy, Pi.sub_apply, show K y = k from hK]
  have path := p.translate ha hat ht.2
  have diff := path.sub (wall_constant κ (T-a) _ path.bound path.drift k)
  have bound {b : ℝ} (h : |b| ≤ M) : |b-k| ≤ 2*M := by
    rw [two_mul]
    exact (abs_sub _ _).trans (add_le_add h hkm)
  have hnear : ∀ᵐ y ∂volume.restrict Ω, ‖vector y-w 0‖ < r 0 → |U 0 y| ≤ η := by
    rw [hr0]
    rcases hstart with ⟨ha0, hi'⟩ | hout
    · filter_upwards [hU 0, hi'] with y hy h
      rwa [hy, add_zero, ha0]
    · filter_upwards [ae_restrict_mem dom.isOpen.measurableSet] with y hy
      exact fun h => ((hout y hy).not_gt h).elim
  have hcmp : ∀ᵐ y ∂volume.restrict Ω, ‖vector y-w (T-a)‖ ≤ r (T-a)/2 →
      |U (T-a) y| ≤ η + (2*M)*Real.exp (-(3/4)*(r (T-a))^2/κ) := by
    refine diff.tube_abs dom hk htime hη (by positivity : 0 ≤ 2*M) hL
      hw hv hw' hr he he0 hr' hrad hd ?_ hnear ?_
    · intro t h
      filter_upwards [hU t, hfull (hshift t h)] with y hy hval
      exact (congrArg abs hy).le.trans (bound hval)
    · intro t h y hy
      exact ⟨bound (hb _ (hshift t h) y hy), fun h' => hwall t h y hy (h'.trans_le (hrb t h).2)⟩
  have hl := (hrb (T-a) (right_mem_Icc.mpr htime)).1
  have hdec' : -(3/4)*(r (T-a))^2/κ ≤ -decay := by
    rw [neg_mul, neg_div, neg_le_neg_iff]
    exact hdec.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hpos.le hl 2) (by norm_num)) hk.le)
  refine hx k _ {y | ‖vector y-w (T-a)‖ < r (T-a)/2} ?_ ?_
  · have hnorm : Continuous (fun y => ‖vector y-w (T-a)‖) :=
      (vectorEquiv.continuous.sub continuous_const).norm
    apply (isOpen_lt hnorm continuous_const).mem_nhds
    simpa only [Set.mem_ofPred_eq, hend, sub_self, norm_zero] using half_pos (hpos.trans_le hl)
  · filter_upwards [hcmp, hU (T-a)] with y hy huv
    intro h
    have hy' := hy (le_of_lt h)
    rw [huv, add_sub_cancel] at hy'
    exact hy'.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr hdec') (by positivity)))

/-- One exceptional set suffices for every admissible window ending at
the observation time, including windows chosen using the endpoint. -/
theorem WallPath.compare (p : WallPath κ S D z W f) (dom : Domain Ω Γ)
    (hk : 0 < κ) {M : ℝ} (hM : 0 ≤ M)
    (hi : ∀ᵐ x ∂volume.restrict Ω, |z 0 x| ≤ M)
    (hb : ∀ t ∈ Icc 0 S, ∀ x ∈ frontier Ω, |f t x| ≤ M) {T : ℝ} (ht : T ∈ Icc 0 S) :
    ∀ᵐ x ∂volume.restrict Ω, ∀ k η decay : ℝ, |k| ≤ M → 0 ≤ η →
      PathWindow D κ T (z 0) f x k η decay → |z T x - k| ≤ η + (2*M)*Real.exp (-decay) := by
  filter_upwards [essential_value Ω (z T)] with x hx
  exact p.compare_at dom hk hM hi hb ht hx

end LocalizedBoundary
