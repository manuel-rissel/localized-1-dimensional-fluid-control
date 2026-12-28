module
public import SingleControl.EndpointRank

/-! # A fixed basis of control directions on an open dense set

The space B carries the smooth topology. The map to A remembers only
the weaker norm in which the endpoint is analytic. Along lines the real
identity theorem transfers density to the stronger topology on B.
-/

@[expose] public noncomputable section
namespace SingleControl.EndpointRank
open Set Filter Metric
open scoped Topology

variable {A E : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The Jacobian of a fixed finite-dimensional probe is analytic. -/
theorem analytic_minor {P : A → E} (hP : AnalyticOnNhd ℝ P univ)
    (D : E →L[ℝ] A) :
    AnalyticOnNhd ℝ (fun x => ((fderiv ℝ P x).comp D).det) univ := by
  let b := Module.finBasis ℝ E
  intro x hx
  simp only [ContinuousLinearMap.det, ← LinearMap.det_toMatrix b, Matrix.det_apply',
    LinearMap.toMatrix_apply]
  refine Finset.analyticAt_fun_sum _ fun σ _ => analyticAt_const.mul ?_
  refine Finset.analyticAt_fun_prod _ fun i _ => ?_
  let coord : E →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (b.coord (σ i))
  let ev : (A →L[ℝ] E) →L[ℝ] E := ContinuousLinearMap.apply ℝ E (D (b i))
  exact ((coord.comp ev).analyticAt _).comp (hP.fderiv x hx)

variable {B : Type} [TopologicalSpace B] [AddCommGroup B] [Module ℝ B]
  [ContinuousAdd B] [ContinuousSMul ℝ B]

/-- A single nonzero value rules out vanishing on any open set, even
when the parameter topology is finer than the analytic norm topology. -/
theorem open_dense {q : A → ℝ} (hq : AnalyticOnNhd ℝ q univ)
    (i : B →L[ℝ] A) {p : B} (hp : q (i p) ≠ 0) :
    IsOpen {x | q (i x) ≠ 0} ∧ Dense {x | q (i x) ≠ 0} := by
  refine ⟨isOpen_ne_fun (hq.continuous.comp i.continuous) continuous_const, ?_⟩
  intro x
  let u := fun t : ℝ => x + t • (p - x)
  have hu : Continuous u := continuous_const.add (continuous_id.smul continuous_const)
  have hz : u 0 = x := by simp [u]
  have ho : u 1 = p := by simp [u]
  have ha : AnalyticOnNhd ℝ (q ∘ i ∘ u) univ := by
    intro t _
    refine AnalyticAt.comp (f := i ∘ u) (x := t) (hq _ (mem_univ (i (u t)))) ?_
    have he : i ∘ u = fun r : ℝ => i x + r • i (p-x) := by
      ext r
      simp [u]
    rw [he]
    exact analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  by_contra h
  have hd : ∀ᶠ y in 𝓝 x, y ∉ closure {z | q (i z) ≠ 0} :=
    isClosed_closure.isOpen_compl.mem_nhds h
  have ht : Tendsto u (𝓝 0) (𝓝 x) := hz ▸ hu.continuousAt (x := 0)
  have he : q ∘ i ∘ u = fun _ => (0:ℝ) := by
    apply ha.eq_of_eventuallyEq analyticOnNhd_const (z₀ := 0)
    filter_upwards [ht.eventually hd] with t h'
    exact by_contra fun hn => h' (subset_closure hn)
  apply hp
  simpa only [Function.comp_apply, ho] using congrFun he 1

/-- A fixed list of admissible coefficients whose derivative images
are a basis on a common open dense set of admissible controls. -/
theorem basis_on_open_dense {m : ℕ} (b : Module.Basis (Fin m) ℝ E)
    {P : A → E} (hP : AnalyticOnNhd ℝ P univ)
    (i : B →L[ℝ] A) (hi : Function.Surjective i)
    (f : C(closedBall (0 : E) 1, A))
    (hf : ∀ y : closedBall (0 : E) 1, ‖(y:E) - P (f y)‖ < 1/2) :
    ∃ (h : Fin m → B) (U : Set B), IsOpen U ∧ Dense U ∧
      ∀ x ∈ U, ∃ v : Module.Basis (Fin m) ℝ E,
        ∀ j, v j = fderiv ℝ P (i x) (i (h j)) := by
  obtain ⟨a,D,ha⟩ := full_rank (fun x => (hP x (mem_univ x)).differentiableAt) f hf
  obtain ⟨p,hp⟩ := hi a
  subst a
  choose h hh using fun j => hi (D (b j))
  obtain ⟨ho,hd⟩ := open_dense (analytic_minor hP D) i ha
  refine ⟨h,_,ho,hd,?_⟩
  intro x hx
  let e := ((fderiv ℝ P (i x)).comp D).toContinuousLinearEquivOfDetNeZero hx
  refine ⟨b.map e.toLinearEquiv,fun j => ?_⟩
  rw [Module.Basis.map_apply,hh]
  rfl

end SingleControl.EndpointRank
