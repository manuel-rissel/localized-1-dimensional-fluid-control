module
public import ControlFoundations.PhysicalApproximation
public import ControlFoundations.ActuatorFormula
public import FlowAnalysis.LocalizedPeriodicLift

/-! # Testing a weakly divergence-free field with chart coordinates -/

@[expose] public noncomputable section
namespace SingleControl.PeriodicExtra
open Set Filter MeasureTheory FlowAnalysis ControlFoundations ControlFoundations.Registry
open LocalizedPeriodicLift (cutoff cutoff_support_norm)
open Periodization (periodize_eq_of_support_margin)
open PeriodicVortices (periodizeVector periodizeVector_contDiff periodizeVector_shift
  fst_support_bound snd_support_bound)
open PeriodWeakDivergence (SmoothScalar derivative derivative_toTorus)
open scoped Topology ContDiff ComplexConjugate
attribute [local irreducible] TorusSobolev.HasOrder

variable {d : ℝ} {z : Plane}

/-- A single globally smooth periodic vector field agreeing with the
displacement from the chart centre on a neighbourhood of the closed box. -/
theorem chart_extension (z : Plane) (hd : 0 ≤ d) (hp : 2*d < period) :
    ∃ U : PeriodGeometry.Field period, ∀ x : Plane, ‖x-z‖ ≤ d →
      (U : Plane → Plane) =ᶠ[𝓝 x] fun y => y-z := by
  obtain ⟨r,hdr,hr⟩ := exists_between (show d < period/2 by linarith)
  have hr' := hd.trans_lt hdr
  let v (x : Plane) := cutoff hr' hr x • x
  have hv : ContDiff ℝ ∞ v := (cutoff hr' hr).contDiff.smul contDiff_id
  have hs (x : Plane) (hx : v x ≠ 0) : ‖x‖ ≤ (r + period/2)/2 := by
    apply cutoff_support_norm hr' hr
    intro he
    exact hx (by simp only [v,he,zero_smul])
  let U : PeriodGeometry.Field period := ⟨fun x => periodizeVector period v (x-z),
    (periodizeVector_contDiff period_pos hv hs).comp (contDiff_id.sub contDiff_const),by
      intro x n
      dsimp only
      rw [add_sub_right_comm,periodizeVector_shift]⟩
  refine ⟨U,fun x hx => ?_⟩
  have hn : ∀ᶠ y : Plane in 𝓝 x, ‖y-z‖ < r :=
    (continuousAt_id.sub continuousAt_const).norm.eventually (gt_mem_nhds (hx.trans_lt hdr))
  filter_upwards [hn] with y hy
  have he : v (y-z) = y-z := by
    unfold v
    rw [(cutoff hr' hr).one_of_mem_closedBall
      (by simpa only [Metric.mem_closedBall,dist_zero_right,cutoff] using hy.le),one_smul]
  have hmargin : (r + period/2)/2 + ‖y-z‖ < period := by linarith
  change periodizeVector period v (y-z) = y-z
  rw [periodizeVector,periodize_eq_of_support_margin period_pos (fst_support_bound hs) _ hmargin,
    periodize_eq_of_support_margin period_pos (snd_support_bound hs) _ hmargin,he]

/-- Any prescribed linear functional can be used as an exact local
gradient, including at points represented by another fundamental cell. -/
theorem chart_test (z : Plane) (hd : 0 ≤ d) (hp : 2*d < period)
    (l : Plane →L[ℝ] ℂ) :
    ∃ φ : SmoothScalar period, ∀ x : Plane, ‖x-z‖ ≤ d →
      ∀ i : Fin 2, derivative period_pos φ i (toTorus x) = l (direction i) := by
  obtain ⟨U,hU⟩ := chart_extension z hd hp
  let f : C(Torus,ℂ) := ⟨fun q => l (PeriodGeometry.quotient period_pos U q),
    l.continuous.comp (PeriodGeometry.quotient period_pos U).continuous⟩
  have he : (fun x => f (PeriodGeometry.toTorus period x)) = fun x => l (U.val x) := by
    funext x
    exact congrArg l (PeriodGeometry.quotient_toTorus period_pos U x)
  let φ : SmoothScalar period := ⟨f,by
    rw [he]
    exact l.contDiff.comp (PeriodGeometry.smooth U)⟩
  refine ⟨φ,?_⟩
  intro x hx i
  have hloc : (fun y => f (PeriodGeometry.toTorus period y)) =ᶠ[𝓝 x]
      (fun y => l y - l z) := by
    rw [he]
    filter_upwards [hU x hx] with y hy
    exact (congrArg l hy).trans (map_sub l y z)
  have hd' : HasFDerivAt (fun y => l y - l z) l x := l.hasFDerivAt.sub_const _
  exact (derivative_toTorus period_pos φ i x).trans
    (congrArg (fun g : Plane →L[ℝ] ℂ => g (direction i))
      ((hd'.congr_of_eventuallyEq hloc).fderiv))

/-- Weak divergence against the two chart coordinates forces vanishing
mean. No continuity, stream function, or a priori lift of the velocity is
assumed. Support here is an almost-everywhere condition on L² classes. -/
theorem chart_mean (hd : 0 ≤ d) (hp : 2*d < period) {U : L2}
    (hU : IsWeaklySolenoidal U)
    (hs : ∀ i : Fin 2, ∀ᵐ q ∂haar, U i q ≠ 0 →
      ∃ x : Plane, ‖x-z‖ ≤ d ∧ toTorus x = q) : mean U = 0 := by
  funext i
  let l : Plane →L[ℝ] ℂ := Complex.ofRealCLM.comp
    (if i = 0 then ContinuousLinearMap.fst ℝ ℝ ℝ else ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hl (j : Fin 2) : l (direction j) = if j = i then 1 else 0 := by
    fin_cases i <;> fin_cases j <;> simp [l,direction]
  obtain ⟨φ,hφ⟩ := chart_test z hd hp l
  have h := PhysicalObservations.weaklySolenoidal_period hU φ
  change (∑ j : Fin 2, ∫ q, conj (derivative period_pos φ j q) * U j q ∂haar) = 0 at h
  have he (j : Fin 2) : (∫ q, conj (derivative period_pos φ j q) * U j q ∂haar) =
      if j = i then mean U j else 0 := by
    calc
      _ = ∫ q, conj (l (direction j)) * U j q ∂haar := by
        apply integral_congr_ae
        filter_upwards [hs j] with q hq
        by_cases hu : U j q = 0
        · rw [hu,mul_zero,mul_zero]
        obtain ⟨x,hx,rfl⟩ := hq hu
        rw [hφ x hx j]
      _ = _ := by
        rw [hl]
        split <;> simp [mean]
  simpa only [he,Finset.sum_ite_eq',Finset.mem_univ,ite_true,Pi.zero_apply] using h

/-- A closed injective Euclidean chart has strict room for these tests. -/
theorem chart_size (hi : InjOn toTorus {x : Plane | ActuatorFormula.radius (x-z) ≤ d}) :
    2*d < period := by
  by_contra! h
  have hp := period_pos
  have hm (t : ℝ) (ht : |t| ≤ d) :
      z + (t,0) ∈ {x : Plane | ActuatorFormula.radius (x-z) ≤ d} := by
    simpa only [mem_ofPred_eq,add_sub_cancel_left,ActuatorFormula.radius,
      zero_pow (by decide : 2 ≠ 0),add_zero,Real.sqrt_sq_eq_abs] using ht
  have he := PeriodGeometry.toTorus_shift period (z + (-(period/2),0)) (1,0)
  rw [show z + (-(period/2),0) + Periodization.shift period (1,0) = z + (period/2,0) by
    ext <;> simp [Periodization.shift]
    ring] at he
  have hw := hi (hm (period/2) (by rw [abs_of_pos (by positivity)]; linarith))
    (hm (-(period/2)) (by rw [abs_neg,abs_of_pos (by positivity)]; linarith)) he
  have := congrArg Prod.fst (add_left_cancel hw)
  change period/2 = -(period/2) at this
  linarith

end SingleControl.PeriodicExtra
