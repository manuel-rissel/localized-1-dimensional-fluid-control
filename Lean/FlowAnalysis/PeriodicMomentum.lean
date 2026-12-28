module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.MathlibImports

@[expose] public section

/-!
# Momentum balance for classical periodic fields

Integrate over a period cell using ordinary Lebesgue measure. The
product rule and periodicity cancel convection componentwise. The time
derivatives are local to an arbitrary open set `J`. On closed intervals
contained in `J`, integration yields the finite-time balance. The endpoint
versions require the equation only in the interior and continuity of
momentum at both ends. These arguments concern classical representatives.
-/

open MeasureTheory Set
open scoped Topology

namespace FlowAnalysis.PeriodicMomentum

abbrev Plane := ℝ × ℝ

/-- Ordinary Lebesgue measure on a square period cell. -/
noncomputable def cellMeasure (L : ℝ) : Measure Plane :=
  (volume.restrict (Icc 0 L)).prod (volume.restrict (Icc 0 L))

/-- The unnormalized spatial integral, not the spatial average. -/
noncomputable def cellIntegral (L : ℝ) (f : Plane → ℝ) : ℝ :=
  ∫ z, f z ∂cellMeasure L

theorem continuous_integrable_cell (L : ℝ) (f : Plane → ℝ)
    (hf : Continuous f) : Integrable f (cellMeasure L) := by
  rw [cellMeasure, Measure.prod_restrict]
  exact hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)

theorem cellIntegral_add (L : ℝ) (f g : Plane → ℝ)
    (hf : Continuous f) (hg : Continuous g) :
    cellIntegral L (fun z => f z + g z) = cellIntegral L f + cellIntegral L g :=
  integral_add (continuous_integrable_cell L f hf) (continuous_integrable_cell L g hg)

theorem cellIntegral_sub (L : ℝ) (f g : Plane → ℝ)
    (hf : Continuous f) (hg : Continuous g) :
    cellIntegral L (fun z => f z - g z) = cellIntegral L f - cellIntegral L g :=
  integral_sub (continuous_integrable_cell L f hf) (continuous_integrable_cell L g hg)

theorem cellIntegral_const_mul (L c : ℝ) (f : Plane → ℝ) :
    cellIntegral L (fun z => c * f z) = c * cellIntegral L f := by
  exact integral_const_mul c f

/-- The one-dimensional cancellation is an application of the actual FTC. -/
theorem periodic_derivative_integral_zero (L : ℝ) (hL : 0 ≤ L)
    (f df : ℝ → ℝ) (hdf : Continuous df)
    (hd : ∀ x, HasDerivAt f (df x) x) (hp : Function.Periodic f L) :
    (∫ x in Icc 0 L, df x) = 0 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hL]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (hdf.intervalIntegrable 0 L)]
  have hperiod : f L = f 0 := by simpa only [zero_add] using hp 0
  rw [hperiod, sub_self]

/-- Periodic scalar fields with genuine continuous partial derivatives.
The fields of the structure specify regularity data, not integral identities. -/
structure PeriodicC1 (L : ℝ) where
  value : Plane → ℝ
  dx : Plane → ℝ
  dy : Plane → ℝ
  continuous_value : Continuous value
  continuous_dx : Continuous dx
  continuous_dy : Continuous dy
  hasDerivAt_x : ∀ x y, HasDerivAt (fun a => value (a, y)) (dx (x, y)) x
  hasDerivAt_y : ∀ x y, HasDerivAt (fun b => value (x, b)) (dy (x, y)) y
  periodic_x : ∀ y, Function.Periodic (fun x => value (x, y)) L
  periodic_y : ∀ x, Function.Periodic (fun y => value (x, y)) L

namespace PeriodicC1

/-- Multiplication uses the actual scalar product rule in each coordinate. -/
noncomputable def mul {L : ℝ} (f g : PeriodicC1 L) : PeriodicC1 L where
  value z := f.value z * g.value z
  dx z := f.dx z * g.value z + f.value z * g.dx z
  dy z := f.dy z * g.value z + f.value z * g.dy z
  continuous_value := f.continuous_value.mul g.continuous_value
  continuous_dx := (f.continuous_dx.mul g.continuous_value).add
    (f.continuous_value.mul g.continuous_dx)
  continuous_dy := (f.continuous_dy.mul g.continuous_value).add
    (f.continuous_value.mul g.continuous_dy)
  hasDerivAt_x x y := (f.hasDerivAt_x x y).mul (g.hasDerivAt_x x y)
  hasDerivAt_y x y := (f.hasDerivAt_y x y).mul (g.hasDerivAt_y x y)
  periodic_x y x := congrArg₂ (fun a b : ℝ => a * b)
    (f.periodic_x y x) (g.periodic_x y x)
  periodic_y x y := congrArg₂ (fun a b : ℝ => a * b)
    (f.periodic_y x y) (g.periodic_y x y)

theorem integral_dx_zero {L : ℝ} (hL : 0 ≤ L) (f : PeriodicC1 L) :
    cellIntegral L f.dx = 0 := by
  unfold cellIntegral cellMeasure
  rw [integral_prod_symm _ (continuous_integrable_cell L f.dx f.continuous_dx)]
  have hinner : ∀ y : ℝ, (∫ x in Icc 0 L, f.dx (x, y)) = 0 := by
    intro y
    exact periodic_derivative_integral_zero L hL _ _
      (f.continuous_dx.comp (continuous_id.prodMk continuous_const))
      (fun x => f.hasDerivAt_x x y) (f.periodic_x y)
  simp only [hinner, integral_zero]

theorem integral_dy_zero {L : ℝ} (hL : 0 ≤ L) (f : PeriodicC1 L) :
    cellIntegral L f.dy = 0 := by
  unfold cellIntegral cellMeasure
  rw [integral_prod _ (continuous_integrable_cell L f.dy f.continuous_dy)]
  have hinner : ∀ x : ℝ, (∫ y in Icc 0 L, f.dy (x, y)) = 0 := by
    intro x
    exact periodic_derivative_integral_zero L hL _ _
      (f.continuous_dy.comp (continuous_const.prodMk continuous_id))
      (fun y => f.hasDerivAt_y x y) (f.periodic_y x)
  simp only [hinner, integral_zero]

end PeriodicC1

/-- The integral of an actual periodic divergence is zero. -/
theorem divergence_integral_zero {L : ℝ} (hL : 0 ≤ L)
    (F G : PeriodicC1 L) :
    cellIntegral L (fun z => F.dx z + G.dy z) = 0 := by
  rw [cellIntegral_add L _ _ F.continuous_dx G.continuous_dy,
    F.integral_dx_zero hL, G.integral_dy_zero hL, add_zero]

/-- The transport term for any component has zero spatial integral when the
velocity is divergence free. The proof constructs both fluxes `u w` and `v w`.
It does not assume cancellation of the transport integral. -/
theorem advection_integral_zero {L : ℝ} (hL : 0 ≤ L)
    (u v w : PeriodicC1 L) (hdiv : ∀ z, u.dx z + v.dy z = 0) :
    cellIntegral L (fun z => u.value z * w.dx z + v.value z * w.dy z) = 0 := by
  have hflux := divergence_integral_zero hL (u.mul w) (v.mul w)
  have heq : (fun z => (u.mul w).dx z + (v.mul w).dy z) =
      (fun z => u.value z * w.dx z + v.value z * w.dy z) := by
    funext z
    dsimp [PeriodicC1.mul]
    calc
      _ = (u.dx z + v.dy z) * w.value z +
          (u.value z * w.dx z + v.value z * w.dy z) := by ring
      _ = _ := by rw [hdiv z, zero_mul, zero_add]
  rw [heq] at hflux
  exact hflux

/-- A classical periodic scalar with first derivatives themselves in `C¹`.
The compatibility equalities ensure that the second derivatives below really
differentiate the first derivatives of the original function. -/
structure PeriodicC2 (L : ℝ) extends PeriodicC1 L where
  derivativeX : PeriodicC1 L
  derivativeY : PeriodicC1 L
  derivativeX_value : derivativeX.value = dx
  derivativeY_value : derivativeY.value = dy

namespace PeriodicC2

noncomputable def laplacian {L : ℝ} (w : PeriodicC2 L) (z : Plane) : ℝ :=
  w.derivativeX.dx z + w.derivativeY.dy z

theorem continuous_laplacian {L : ℝ} (w : PeriodicC2 L) :
    Continuous w.laplacian :=
  w.derivativeX.continuous_dx.add w.derivativeY.continuous_dy

theorem hasDerivAt_xx {L : ℝ} (w : PeriodicC2 L) (x y : ℝ) :
    HasDerivAt (fun a => w.dx (a, y)) (w.derivativeX.dx (x, y)) x := by
  rw [← w.derivativeX_value]
  exact w.derivativeX.hasDerivAt_x x y

theorem hasDerivAt_yy {L : ℝ} (w : PeriodicC2 L) (x y : ℝ) :
    HasDerivAt (fun b => w.dy (x, b)) (w.derivativeY.dy (x, y)) y := by
  rw [← w.derivativeY_value]
  exact w.derivativeY.hasDerivAt_y x y

theorem laplacian_integral_zero {L : ℝ} (hL : 0 ≤ L) (w : PeriodicC2 L) :
    cellIntegral L w.laplacian = 0 :=
  divergence_integral_zero hL w.derivativeX w.derivativeY

end PeriodicC2

/-- One component of the spatially integrated physical Navier--Stokes
equation. `hPDE` is the pointwise equation; `pressureDirection` chooses one of
the two actual pressure partial derivatives. In applications `w` is the
corresponding velocity component. -/
theorem integrated_component_balance {L : ℝ} (hL : 0 ≤ L)
    (u v : PeriodicC1 L) (w : PeriodicC2 L) (p : PeriodicC1 L)
    (ν : ℝ) (ut force pressureDerivative : Plane → ℝ)
    (hut : Continuous ut)
    (hdiv : ∀ z, u.dx z + v.dy z = 0)
    (pressureDirection : pressureDerivative = p.dx ∨ pressureDerivative = p.dy)
    (hPDE : ∀ z, ut z - ν * w.laplacian z +
      (u.value z * w.dx z + v.value z * w.dy z) + pressureDerivative z = force z) :
    cellIntegral L ut = cellIntegral L force := by
  have hpcont : Continuous pressureDerivative := by
    rcases pressureDirection with h | h
    · simpa only [h] using p.continuous_dx
    · simpa only [h] using p.continuous_dy
  have hpzero : cellIntegral L pressureDerivative = 0 := by
    rcases pressureDirection with h | h
    · rw [h, p.integral_dx_zero hL]
    · rw [h, p.integral_dy_zero hL]
  have hc : Continuous (fun z => u.value z * w.dx z + v.value z * w.dy z) :=
    (u.continuous_value.mul w.continuous_dx).add
      (v.continuous_value.mul w.continuous_dy)
  have hl : Continuous (fun z => ν * w.laplacian z) :=
    continuous_const.mul w.continuous_laplacian
  have heq : (fun z => ut z - ν * w.laplacian z +
      (u.value z * w.dx z + v.value z * w.dy z) + pressureDerivative z) = force :=
    funext hPDE
  have hi := congrArg (cellIntegral L) heq
  rw [cellIntegral_add L
      (fun z => ut z - ν * w.laplacian z + (u.value z * w.dx z + v.value z * w.dy z))
      pressureDerivative ((hut.sub hl).add hc) hpcont,
    cellIntegral_add L (fun z => ut z - ν * w.laplacian z)
      (fun z => u.value z * w.dx z + v.value z * w.dy z) (hut.sub hl) hc,
    cellIntegral_sub L ut (fun z => ν * w.laplacian z) hut hl, cellIntegral_const_mul,
    w.laplacian_integral_zero hL,
    advection_integral_zero hL u v w.toPeriodicC1 hdiv, hpzero,
    mul_zero, sub_zero, add_zero, add_zero] at hi
  exact hi

/-- Differentiation of the actual spatial integral. The locally uniform
dominating bound is derived from joint continuity on a compact time-space
rectangle; it is not an extra assumed interchange-of-limits identity. -/
theorem hasDerivAt_cellIntegral {J : Set ℝ} (hJ : IsOpen J)
    (L t : ℝ) (ht : t ∈ J) (u du : ℝ → Plane → ℝ)
    (hu : ∀ s ∈ J, Continuous (u s))
    (hdu : ContinuousOn (fun q : ℝ × Plane => du q.1 q.2) (J ×ˢ univ))
    (hd : ∀ s ∈ J, ∀ z, HasDerivAt (fun a => u a z) (du s z) s) :
    HasDerivAt (fun s => cellIntegral L (u s)) (cellIntegral L (du t)) t := by
  obtain ⟨δ, hδ, hδJ⟩ := Metric.isOpen_iff.mp hJ t ht
  let ε : ℝ := δ / 2
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hclosedJ : Icc (t - ε) (t + ε) ⊆ J := by
    intro s hs
    apply hδJ
    simp only [Metric.mem_ball, Real.dist_eq, abs_lt]
    dsimp [ε] at hs
    constructor <;> linarith [hs.1, hs.2]
  have hballClosed : Metric.ball t ε ⊆ Icc (t - ε) (t + ε) := by
    intro s hs
    have habs : |s - t| < ε := by simpa only [Metric.mem_ball, Real.dist_eq] using hs
    rcases abs_lt.mp habs with ⟨ha, hb⟩
    constructor <;> linarith
  have hballJ : Metric.ball t ε ⊆ J := hballClosed.trans hclosedJ
  let K : Set (ℝ × Plane) := (Icc (t - ε) (t + ε)) ×ˢ ((Icc 0 L) ×ˢ (Icc 0 L))
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hKJ : K ⊆ J ×ˢ univ := by
    rintro ⟨s, z⟩ ⟨hs, hz⟩
    exact ⟨hclosedJ hs, mem_univ z⟩
  obtain ⟨C, hC⟩ := (hK.image_of_continuousOn (hdu.mono hKJ)).isBounded.exists_norm_le
  have hmem : ∀ᵐ z ∂cellMeasure L, z ∈ (Icc 0 L) ×ˢ (Icc 0 L) := by
    rw [cellMeasure, Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)
  have hbound : ∀ᵐ z ∂cellMeasure L, ∀ s ∈ Metric.ball t ε, ‖du s z‖ ≤ C := by
    filter_upwards [hmem] with z hz
    intro s hs
    exact hC _ ⟨(s, z), ⟨hballClosed hs, hz⟩, rfl⟩
  have hdu_t : Continuous (du t) :=
    hdu.comp_continuous (continuous_const.prodMk continuous_id) (fun z => ⟨ht, mem_univ z⟩)
  have hmemJ : ∀ᶠ s in 𝓝 t, s ∈ J := hJ.mem_nhds ht
  have hresult := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := cellMeasure L) (F := u) (F' := du) (bound := fun _ => C)
    (x₀ := t) (s := Metric.ball t ε) (Metric.ball_mem_nhds t hε)
    (hmemJ.mono (fun s hs => (hu s hs).aestronglyMeasurable))
    (continuous_integrable_cell L (u t) (hu t ht)) hdu_t.aestronglyMeasurable
    hbound (continuous_integrable_cell L (fun _ => C) continuous_const)
    (Filter.Eventually.of_forall (fun z s hs => hd s (hballJ hs) z))
  exact hresult.2

/-- A classical periodic solution of the physical two-dimensional equation on
an open time set `J`. The functions have arbitrary auxiliary values outside
`J`; no temporal regularity, divergence constraint or equation is required
there, so no backward or global-time solution is presumed.
Every derivative in the equation is connected to the velocity by a genuine
`HasDerivAt` proof. This structure is an explicit premise about a solution,
not a proof that such a solution exists. -/
structure ClassicalSolution (J : Set ℝ) (L ν : ℝ) where
  isOpen_time : IsOpen J
  velocity : ℝ → Fin 2 → PeriodicC2 L
  pressure : ℝ → PeriodicC1 L
  timeDerivative : ℝ → Fin 2 → Plane → ℝ
  force : ℝ → Fin 2 → Plane → ℝ
  continuous_timeDerivative : ∀ i, ContinuousOn
    (fun q : ℝ × Plane => timeDerivative q.1 i q.2) (J ×ˢ univ)
  hasDerivAt_time : ∀ t ∈ J, ∀ i z, HasDerivAt
    (fun a => (velocity a i).value z) (timeDerivative t i z) t
  divergence_free : ∀ t ∈ J, ∀ z, (velocity t 0).dx z + (velocity t 1).dy z = 0
  equation : ∀ t ∈ J, ∀ i z, timeDerivative t i z - ν * (velocity t i).laplacian z +
    ((velocity t 0).value z * (velocity t i).dx z +
      (velocity t 1).value z * (velocity t i).dy z) +
    (if i = 0 then (pressure t).dx z else (pressure t).dy z) = force t i z

namespace ClassicalSolution

/-- The differential momentum balance, component by component,
for an actual classical periodic solution of the physical equation. -/
theorem hasDerivAt_momentum {J : Set ℝ} {L ν : ℝ} (S : ClassicalSolution J L ν)
    (hL : 0 ≤ L) (t : ℝ) (ht : t ∈ J) (i : Fin 2) :
    HasDerivAt (fun s => cellIntegral L (S.velocity s i).value)
      (cellIntegral L (S.force t i)) t := by
  have hcont : Continuous (S.timeDerivative t i) :=
    (S.continuous_timeDerivative i).comp_continuous
      (continuous_const.prodMk continuous_id) (fun z => ⟨ht, mem_univ z⟩)
  have hbalance := integrated_component_balance hL
    (S.velocity t 0).toPeriodicC1 (S.velocity t 1).toPeriodicC1
    (S.velocity t i) (S.pressure t) ν (S.timeDerivative t i) (S.force t i)
    (fun z => if i = 0 then (S.pressure t).dx z else (S.pressure t).dy z)
    hcont (S.divergence_free t ht) (by
      by_cases hi : i = 0
      · left; simp only [hi, ↓reduceIte]
      · right; simp only [hi, ↓reduceIte]) (S.equation t ht i)
  rw [← hbalance]
  exact hasDerivAt_cellIntegral S.isOpen_time L t ht (fun s => (S.velocity s i).value)
    (fun s => S.timeDerivative s i) (fun s _ => (S.velocity s i).continuous_value)
    (S.continuous_timeDerivative i) (fun s hs z => S.hasDerivAt_time s hs i z)

/-- Integrated momentum balance on a finite time interval contained in `J`. Integrability
of the total forcing is an explicit hypothesis; the balance identity is proved. -/
theorem momentum_balance {J : Set ℝ} {L ν : ℝ} (S : ClassicalSolution J L ν)
    (hL : 0 ≤ L) (a b : ℝ) (hab : uIcc a b ⊆ J) (i : Fin 2)
    (hforce : IntervalIntegrable (fun t => cellIntegral L (S.force t i)) volume a b) :
    cellIntegral L (S.velocity b i).value - cellIntegral L (S.velocity a i).value =
      ∫ t in a..b, cellIntegral L (S.force t i) := by
  symm
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => S.hasDerivAt_momentum hL t (hab ht) i) hforce

/-- A finite forward interval needs no solution before its initial time.
The classical equation holds in its interior; the scalar momentum is assumed
continuous up to the endpoints, and the total force is interval integrable. -/
theorem momentum_balance_closed_interval {J : Set ℝ} {L ν : ℝ}
    (S : ClassicalSolution J L ν) (hL : 0 ≤ L)
    (a b : ℝ) (hab : a ≤ b) (hinterior : Ioo a b ⊆ J) (i : Fin 2)
    (hcontinuous : ContinuousOn (fun t => cellIntegral L (S.velocity t i).value) (Icc a b))
    (hforce : IntervalIntegrable (fun t => cellIntegral L (S.force t i)) volume a b) :
    cellIntegral L (S.velocity b i).value - cellIntegral L (S.velocity a i).value =
      ∫ t in a..b, cellIntegral L (S.force t i) := by
  symm
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hcontinuous
    (fun t ht => S.hasDerivAt_momentum hL t (hinterior ht) i) hforce

/-- Zero total forcing implies exact conservation of momentum. -/
theorem momentum_conserved {J : Set ℝ} {L ν : ℝ} (S : ClassicalSolution J L ν)
    (hL : 0 ≤ L) (a b : ℝ) (hab : uIcc a b ⊆ J) (i : Fin 2)
    (hzero : ∀ t ∈ J, cellIntegral L (S.force t i) = 0) :
    cellIntegral L (S.velocity b i).value = cellIntegral L (S.velocity a i).value := by
  have hforce : IntervalIntegrable (fun t => cellIntegral L (S.force t i)) volume a b := by
    apply (intervalIntegrable_congr (g := fun _ : ℝ => (0 : ℝ)) ?_).mpr
      intervalIntegrable_const
    intro t ht
    exact hzero t (hab (uIoc_subset_uIcc ht))
  have hb := S.momentum_balance hL a b hab i hforce
  have hint : (∫ t in a..b, cellIntegral L (S.force t i)) = 0 := by
    calc
      _ = ∫ _ in a..b, (0 : ℝ) :=
        intervalIntegral.integral_congr (fun t ht => hzero t (hab ht))
      _ = 0 := intervalIntegral.integral_zero
  rw [hint] at hb
  exact sub_eq_zero.mp hb

/-- Conservation up to forward-time endpoints follows from interior zero
forcing and continuity of the actual momentum. No equation or time derivative
is required at either endpoint. -/
theorem momentum_conserved_closed_interval {J : Set ℝ} {L ν : ℝ}
    (S : ClassicalSolution J L ν) (hL : 0 ≤ L)
    (a b : ℝ) (hab : a ≤ b) (hinterior : Ioo a b ⊆ J) (i : Fin 2)
    (hcontinuous : ContinuousOn (fun t => cellIntegral L (S.velocity t i).value) (Icc a b))
    (hzero : ∀ t ∈ J, cellIntegral L (S.force t i) = 0) :
    cellIntegral L (S.velocity b i).value = cellIntegral L (S.velocity a i).value := by
  have hderiv : ∀ t ∈ Ioo a b,
      HasDerivAt (fun s => cellIntegral L (S.velocity s i).value) 0 t := by
    intro t ht
    have h := S.hasDerivAt_momentum hL t (hinterior ht) i
    simpa only [hzero t (hinterior ht)] using h
  have hb := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hcontinuous
    hderiv intervalIntegrable_const
  rw [intervalIntegral.integral_zero] at hb
  exact sub_eq_zero.mp hb.symm

end ClassicalSolution

end FlowAnalysis.PeriodicMomentum
