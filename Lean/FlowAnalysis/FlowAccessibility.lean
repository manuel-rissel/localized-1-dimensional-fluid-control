module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.VisitingLoops

@[expose] public section

/-!
# From first-order flow identities to local accessibility

The less standard step in the visiting construction is the passage from
pointwise spanning to open finite-word orbits.  This module supplies the
derivative calculation rather than assuming an invertible derivative of the
two-flow endpoint map.  The ODE input consists of differentiable flow maps,
their time derivatives at zero, and the identity time-zero map.
-/

open Set Filter
open scoped Topology

namespace FlowAnalysis.FlowAccessibility

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- At time zero the joint flow derivative is `τ • Z + v`. -/
noncomputable def flowDerivative (Z : E) : ℝ × E →L[ℝ] E :=
  (ContinuousLinearMap.fst ℝ ℝ E).smulRight Z + ContinuousLinearMap.snd ℝ ℝ E

@[simp] theorem flowDerivative_apply (Z : E) (p : ℝ × E) :
    flowDerivative Z p = p.1 • Z + p.2 := rfl

/-- The derivative of the two-flow endpoint map. -/
noncomputable def twoFieldDerivative (Z W : E) : ℝ × ℝ →L[ℝ] E :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight Z +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight W

@[simp] theorem twoFieldDerivative_apply (Z W : E) (p : ℝ × ℝ) :
    twoFieldDerivative Z W p = p.1 • Z + p.2 • W := rfl

/-- Joint differentiability, the velocity at time zero, and the identity
spatial map determine the full joint derivative.  The spatial identity is
needed only locally, so this theorem applies inside a coordinate chart. -/
theorem hasFDerivAt_flow_from_time_derivative
    (F : ℝ × E → E) (x Z : E)
    (hF : DifferentiableAt ℝ F (0, x))
    (htime : HasDerivAt (fun t => F (t, x)) Z 0)
    (hzero : (fun y => F (0, y)) =ᶠ[𝓝 x] id) :
    HasFDerivAt F (flowDerivative Z) (0, x) := by
  let D := fderiv ℝ F (0, x)
  have hD : HasFDerivAt F D (0, x) := hF.hasFDerivAt
  have hleft : D (1, 0) = Z := by
    have h := hD.comp_hasDerivAt (0 : ℝ)
      ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) x))
    exact h.unique htime
  have hright : D.comp (ContinuousLinearMap.inr ℝ ℝ E) = ContinuousLinearMap.id ℝ E := by
    have h := hD.comp x (hasFDerivAt_prodMk_right (0 : ℝ) x)
    have hi : HasFDerivAt (fun y => F (0, y)) (ContinuousLinearMap.id ℝ E) x :=
      (hasFDerivAt_id x).congr_of_eventuallyEq hzero
    exact h.unique hi
  have hDeq : D = flowDerivative Z := by
    apply ContinuousLinearMap.ext
    intro p
    have hsplit : p = p.1 • (1, (0 : E)) + (0, p.2) := by
      ext <;> simp
    calc
      D p = D (p.1 • (1, (0 : E)) + (0, p.2)) := congrArg D hsplit
      _ = p.1 • D (1, 0) + D (0, p.2) := by rw [map_add, map_smul]
      _ = p.1 • Z + p.2 := by
        rw [hleft]
        have hv := congrArg (fun A : E →L[ℝ] E => A p.2) hright
        simpa using congrArg (fun z => p.1 • Z + z) hv
      _ = flowDerivative Z p := rfl
  rwa [hDeq] at hD

/-- The chain rule gives the two-flow derivative from the already determined
joint derivatives of the individual flows. -/
theorem hasFDerivAt_two_flow
    (F G : ℝ × E → E) (x Z W : E)
    (hF : HasFDerivAt F (flowDerivative Z) (0, x))
    (hG : HasFDerivAt G (flowDerivative W) (0, x))
    (hFzero : F (0, x) = x) :
    HasFDerivAt (fun p : ℝ × ℝ => G (p.2, F (p.1, x)))
      (twoFieldDerivative Z W) (0, 0) := by
  have hinner : HasFDerivAt (fun p : ℝ × ℝ => F (p.1, x))
      ((flowDerivative Z).comp ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod 0)) (0, 0) :=
    hF.comp (0, 0) (hasFDerivAt_fst.prodMk (hasFDerivAt_const x (0, 0)))
  have hpair := hasFDerivAt_snd.prodMk hinner
  have hG' : HasFDerivAt G (flowDerivative W) ((0 : ℝ), F (0, x)) := by
    simpa [hFzero] using hG
  have hcomp := hG'.comp (0, 0) hpair
  have hmap : (flowDerivative W).comp
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        ((flowDerivative Z).comp ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod 0))) =
      twoFieldDerivative Z W := by
    apply ContinuousLinearMap.ext
    intro p
    simp [twoFieldDerivative, flowDerivative, add_comm]
  rw [hmap] at hcomp
  exact hcomp

abbrev Plane := ℝ × ℝ

/-- The determinant of the two coordinate velocity vectors. -/
def planeDet (Z W : Plane) : ℝ := Z.1 * W.2 - Z.2 * W.1

noncomputable def determinantFunctional (Z : Plane) : Plane →L[ℝ] ℝ :=
  Z.1 • ContinuousLinearMap.snd ℝ ℝ ℝ - Z.2 • ContinuousLinearMap.fst ℝ ℝ ℝ

@[simp] theorem determinantFunctional_apply (Z W : Plane) :
    determinantFunctional Z W = planeDet Z W := rfl

/-- Pointwise spanning in the plane supplies a pair with nonzero determinant;
no basis or invertible endpoint derivative is an input. -/
theorem exists_pair_det_ne_zero {J : Type*} (Z : J → Plane)
    (hspan : Submodule.span ℝ (Set.range Z) = ⊤) :
    ∃ i j, planeDet (Z i) (Z j) ≠ 0 := by
  by_contra h
  push Not at h
  have hzero : ∀ i, Z i = 0 := by
    intro i
    have hker : Submodule.span ℝ (Set.range Z) ≤
        LinearMap.ker (determinantFunctional (Z i)).toLinearMap := by
      apply Submodule.span_le.mpr
      rintro y ⟨j, rfl⟩
      exact h i j
    have hall : ∀ y, planeDet (Z i) y = 0 := by
      intro y
      apply hker
      rw [hspan]
      trivial
    have h1 := hall (0, 1)
    have h2 := hall (1, 0)
    apply Prod.ext
    · simpa [planeDet] using h1
    · simpa [planeDet] using h2
  have hbot : Submodule.span ℝ (Set.range Z) = ⊥ := by
    apply Submodule.span_eq_bot.mpr
    rintro y ⟨i, rfl⟩
    exact hzero i
  have hbad : ((1, 0) : Plane) ∈ (⊥ : Submodule ℝ Plane) := by
    rw [← hbot, hspan]
    trivial
  have heq := (Submodule.mem_bot ℝ).mp hbad
  have := congrArg Prod.fst heq
  norm_num at this

/-- A nonzero determinant gives a bijective two-field derivative.  Both
inverse identities are checked with the explicit two by two inverse formula. -/
theorem twoFieldDerivative_bijective (Z W : Plane) (hdet : planeDet Z W ≠ 0) :
    Function.Bijective (twoFieldDerivative Z W) := by
  let inv : Plane → Plane := fun y =>
    ((W.2 * y.1 - W.1 * y.2) / planeDet Z W,
      (-Z.2 * y.1 + Z.1 * y.2) / planeDet Z W)
  have hleft : Function.LeftInverse inv (twoFieldDerivative Z W) := by
    intro p
    apply Prod.ext
    · change (W.2 * (p.1 * Z.1 + p.2 * W.1) -
        W.1 * (p.1 * Z.2 + p.2 * W.2)) / planeDet Z W = p.1
      apply (div_eq_iff hdet).mpr
      unfold planeDet
      ring
    · change (-Z.2 * (p.1 * Z.1 + p.2 * W.1) +
        Z.1 * (p.1 * Z.2 + p.2 * W.2)) / planeDet Z W = p.2
      apply (div_eq_iff hdet).mpr
      unfold planeDet
      ring
  have hright : Function.RightInverse inv (twoFieldDerivative Z W) := by
    intro y
    apply Prod.ext
    · change ((W.2 * y.1 - W.1 * y.2) / planeDet Z W) * Z.1 +
        ((-Z.2 * y.1 + Z.1 * y.2) / planeDet Z W) * W.1 = y.1
      field_simp
      unfold planeDet
      ring
    · change ((W.2 * y.1 - W.1 * y.2) / planeDet Z W) * Z.2 +
        ((-Z.2 * y.1 + Z.1 * y.2) / planeDet Z W) * W.2 = y.2
      field_simp
      unfold planeDet
      ring
  exact ⟨hleft.injective, hright.surjective⟩

/-- The continuous linear equivalence is constructed from the explicit
inverse calculation, not supplied as a hypothesis. -/
noncomputable def twoFieldEquiv (Z W : Plane) (hdet : planeDet Z W ≠ 0) : Plane ≃L[ℝ] Plane :=
  (LinearEquiv.ofBijective (twoFieldDerivative Z W).toLinearMap
    (twoFieldDerivative_bijective Z W hdet)).toContinuousLinearEquiv

@[simp] theorem twoFieldEquiv_coe (Z W : Plane) (hdet : planeDet Z W ≠ 0) :
    (twoFieldEquiv Z W hdet : Plane →L[ℝ] Plane) = twoFieldDerivative Z W := by
  apply ContinuousLinearMap.ext
  intro p
  rfl

section ChartedFlows

variable {X J : Type*} [TopologicalSpace X]

/-- Each real time of each complete flow is an available homeomorphism. -/
def flowGenerators (flow : J → ℝ → X ≃ₜ X) : J × ℝ → X ≃ₜ X :=
  fun p => flow p.1 p.2

/-- For a flow satisfying the group law, inverse letters really are negative
time factors of the same vector field. -/
theorem flow_neg_eq_inverse (flow : J → ℝ → X ≃ₜ X)
    (hzero : ∀ i, flow i 0 = Homeomorph.refl X)
    (hadd : ∀ i s t x, flow i (s + t) x = flow i s (flow i t x))
    (i : J) (t : ℝ) : flow i (-t) = (flow i t).symm := by
  ext x
  apply (flow i t).injective
  rw [← hadd, add_neg_cancel, hzero]
  simp

/-- A finite collection of words uses only finitely many vector-field indices,
even if the original pointwise-spanning family was infinite. -/
noncomputable def usedFlowIndices (words : Finset (List (VisitingLoops.Letter (J × ℝ)))) :
    Finset J := by
  classical
  exact words.biUnion (fun w => w.toFinset.image (fun a => a.1.1))

theorem letter_index_mem_usedFlowIndices
    (words : Finset (List (VisitingLoops.Letter (J × ℝ))))
    (w : List (VisitingLoops.Letter (J × ℝ))) (hw : w ∈ words)
    (a : VisitingLoops.Letter (J × ℝ)) (ha : a ∈ w) :
    a.1.1 ∈ usedFlowIndices words := by
  classical
  exact Finset.mem_biUnion.mpr ⟨w, hw,
    Finset.mem_image.mpr ⟨a, List.mem_toFinset.mpr ha, rfl⟩⟩

/-- The joint flow map written in a fixed local coordinate chart. -/
def coordinateFlow (chart : OpenPartialHomeomorph X Plane)
    (flow : J → ℝ → X ≃ₜ X) (i : J) : ℝ × Plane → Plane :=
  fun p => chart (flow i p.1 (chart.symm p.2))

/-- The actual two-flow endpoint map, before taking coordinates. -/
def twoFlow (flow : J → ℝ → X ≃ₜ X) (i j : J) (x : X) : Plane → X :=
  fun p => flow j p.2 (flow i p.1 x)

theorem twoFlow_reachable (flow : J → ℝ → X ≃ₜ X) (i j : J) (x : X) (p : Plane) :
    VisitingLoops.Reachable (flowGenerators flow) x (twoFlow flow i j x p) := by
  refine ⟨[((i, p.1), true), ((j, p.2), true)], ?_⟩
  rfl

theorem continuous_twoFlow (flow : J → ℝ → X ≃ₜ X)
    (hflow : ∀ i, Continuous (fun p : ℝ × X => flow i p.1 p.2))
    (i j : J) (x : X) : Continuous (twoFlow flow i j x) := by
  exact (hflow j).comp (continuous_snd.prodMk
    ((hflow i).comp (continuous_fst.prodMk continuous_const)))

theorem twoFlow_zero (flow : J → ℝ → X ≃ₜ X)
    (hzero : ∀ i, flow i 0 = Homeomorph.refl X) (i j : J) (x : X) :
    twoFlow flow i j x (0, 0) = x := by
  simp [twoFlow, hzero]

/-- The coordinate time-zero map is the identity on the open chart target. -/
theorem coordinateFlow_zero_eventually (chart : OpenPartialHomeomorph X Plane)
    (flow : J → ℝ → X ≃ₜ X) (hzero : ∀ i, flow i 0 = Homeomorph.refl X)
    (x : X) (hx : x ∈ chart.source) (i : J) :
    (fun y => coordinateFlow chart flow i (0, y)) =ᶠ[𝓝 (chart x)] id := by
  filter_upwards [chart.open_target.mem_nhds (chart.map_source hx)] with y hy
  simpa [coordinateFlow, hzero] using chart.right_inv hy

/-- The ODE velocity at time zero and differentiability of the coordinate
flow suffice for the full joint derivative; no endpoint derivative is assumed. -/
theorem hasFDerivAt_coordinateFlow (chart : OpenPartialHomeomorph X Plane)
    (flow : J → ℝ → X ≃ₜ X) (hzero : ∀ i, flow i 0 = Homeomorph.refl X)
    (x : X) (hx : x ∈ chart.source) (i : J) (Z : Plane)
    (hC1 : ContDiffAt ℝ 1 (coordinateFlow chart flow i) (0, chart x))
    (htime : HasDerivAt (fun t => chart (flow i t x)) Z 0) :
    HasFDerivAt (coordinateFlow chart flow i) (flowDerivative Z) (0, chart x) := by
  apply hasFDerivAt_flow_from_time_derivative _ _ Z hC1.differentiableAt_one
  · simpa only [coordinateFlow, chart.left_inv hx] using htime
  · exact coordinateFlow_zero_eventually chart flow hzero x hx i

/-- Near zero, the composition of coordinate flows is exactly the coordinate
expression of the actual two-flow endpoint.  The inner endpoint is proved to
stay in the chart using continuity and openness of the chart source. -/
theorem chart_twoFlow_eventually (chart : OpenPartialHomeomorph X Plane)
    (flow : J → ℝ → X ≃ₜ X) (hzero : ∀ i, flow i 0 = Homeomorph.refl X)
    (hflow : ∀ i, Continuous (fun p : ℝ × X => flow i p.1 p.2))
    (x : X) (hx : x ∈ chart.source) (i j : J) :
    (fun p : Plane => chart (twoFlow flow i j x p)) =ᶠ[𝓝 (0, 0)]
      (fun p => coordinateFlow chart flow j (p.2,
        coordinateFlow chart flow i (p.1, chart x))) := by
  have hcont : Continuous (fun p : Plane => flow i p.1 x) :=
    (hflow i).comp (continuous_fst.prodMk continuous_const)
  have hsource : ∀ᶠ p : Plane in 𝓝 (0, 0), flow i p.1 x ∈ chart.source :=
    hcont.continuousAt (chart.open_source.mem_nhds (by simpa [hzero] using hx))
  filter_upwards [hsource] with p hp
  simp only [twoFlow, coordinateFlow, chart.left_inv hx, chart.left_inv hp]

/-- The complete chart derivative calculation: the two columns are precisely
the two coordinate velocities, derived by the chain rule from their ODE data. -/
theorem hasFDerivAt_chart_twoFlow (chart : OpenPartialHomeomorph X Plane)
    (flow : J → ℝ → X ≃ₜ X) (hzero : ∀ i, flow i 0 = Homeomorph.refl X)
    (hflow : ∀ i, Continuous (fun p : ℝ × X => flow i p.1 p.2))
    (x : X) (hx : x ∈ chart.source) (i j : J) (Z W : Plane)
    (hi : ContDiffAt ℝ 1 (coordinateFlow chart flow i) (0, chart x))
    (hj : ContDiffAt ℝ 1 (coordinateFlow chart flow j) (0, chart x))
    (hti : HasDerivAt (fun t => chart (flow i t x)) Z 0)
    (htj : HasDerivAt (fun t => chart (flow j t x)) W 0) :
    HasFDerivAt (fun p => chart (twoFlow flow i j x p))
      (twoFieldDerivative Z W) (0, 0) := by
  have hbase : coordinateFlow chart flow i (0, chart x) = chart x := by
    simp [coordinateFlow, hzero, chart.left_inv hx]
  exact (hasFDerivAt_two_flow _ _ (chart x) Z W
    (hasFDerivAt_coordinateFlow chart flow hzero x hx i Z hi hti)
    (hasFDerivAt_coordinateFlow chart flow hzero x hx j W hj htj) hbase).congr_of_eventuallyEq
      (chart_twoFlow_eventually chart flow hzero hflow x hx i j)

/-- The endpoint map is C¹ in coordinates, as a consequence of the C¹ flow maps. -/
theorem contDiffAt_chart_twoFlow (chart : OpenPartialHomeomorph X Plane)
    (flow : J → ℝ → X ≃ₜ X) (hzero : ∀ i, flow i 0 = Homeomorph.refl X)
    (hflow : ∀ i, Continuous (fun p : ℝ × X => flow i p.1 p.2))
    (x : X) (hx : x ∈ chart.source) (i j : J)
    (hi : ContDiffAt ℝ 1 (coordinateFlow chart flow i) (0, chart x))
    (hj : ContDiffAt ℝ 1 (coordinateFlow chart flow j) (0, chart x)) :
    ContDiffAt ℝ 1 (fun p => chart (twoFlow flow i j x p)) (0, 0) := by
  have hinner : ContDiffAt ℝ 1
      (fun p : Plane => coordinateFlow chart flow i (p.1, chart x)) (0, 0) :=
    hi.comp (f := fun p : Plane => (p.1, chart x)) (0, 0)
      (contDiffAt_fst.prodMk contDiffAt_const)
  have hbase : coordinateFlow chart flow i (0, chart x) = chart x := by
    simp [coordinateFlow, hzero, chart.left_inv hx]
  have hj' : ContDiffAt ℝ 1 (coordinateFlow chart flow j)
      (0, coordinateFlow chart flow i (0, chart x)) := by
    rwa [hbase]
  exact (hj'.comp
    (f := fun p : Plane => (p.2, coordinateFlow chart flow i (p.1, chart x)))
    (0, 0) (contDiffAt_snd.prodMk hinner)).congr_of_eventuallyEq
    (chart_twoFlow_eventually chart flow hzero hflow x hx i j)

/-- Pointwise spanning, C¹ flow regularity, and the time derivative supplied
by the ODE imply local finite-word accessibility in a genuine plane chart. -/
theorem orbit_mem_nhds_of_spanning_flows (chart : OpenPartialHomeomorph X Plane)
    (flow : J → ℝ → X ≃ₜ X) (hzero : ∀ i, flow i 0 = Homeomorph.refl X)
    (hflow : ∀ i, Continuous (fun p : ℝ × X => flow i p.1 p.2))
    (x : X) (hx : x ∈ chart.source) (Z : J → Plane)
    (hC1 : ∀ i, ContDiffAt ℝ 1 (coordinateFlow chart flow i) (0, chart x))
    (htime : ∀ i, HasDerivAt (fun t => chart (flow i t x)) (Z i) 0)
    (hspan : Submodule.span ℝ (Set.range Z) = ⊤) :
    VisitingLoops.orbit (flowGenerators flow) x ∈ 𝓝 x := by
  obtain ⟨i, j, hij⟩ := exists_pair_det_ne_zero Z hspan
  apply VisitingLoops.orbit_mem_nhds_of_chart_C1
    (flowGenerators flow) x chart hx (twoFlow flow i j x) (0, 0)
    (twoFieldEquiv (Z i) (Z j) hij)
    (continuous_twoFlow flow hflow i j x).continuousAt
    (contDiffAt_chart_twoFlow chart flow hzero hflow x hx i j (hC1 i) (hC1 j))
  · simpa only [twoFieldEquiv_coe] using
      hasFDerivAt_chart_twoFlow chart flow hzero hflow x hx i j (Z i) (Z j)
        (hC1 i) (hC1 j) (htime i) (htime j)
  · exact twoFlow_zero flow hzero i j x
  · exact twoFlow_reachable flow i j x

/-- The global finite visiting cover follows from first-order flow data
and pointwise spanning.  Local or global accessibility and invertibility of
the endpoint derivative are all conclusions proved in the preceding lemmas. -/
theorem exists_finite_visiting_words_of_spanning_flows [CompactSpace X] [PreconnectedSpace X]
    (chart : X → OpenPartialHomeomorph X Plane)
    (flow : J → ℝ → X ≃ₜ X) (hzero : ∀ i, flow i 0 = Homeomorph.refl X)
    (hflow : ∀ i, Continuous (fun p : ℝ × X => flow i p.1 p.2))
    (hchart : ∀ x, x ∈ (chart x).source) (Z : X → J → Plane)
    (hC1 : ∀ x i, ContDiffAt ℝ 1 (coordinateFlow (chart x) flow i) (0, chart x x))
    (htime : ∀ x i, HasDerivAt (fun t => chart x (flow i t x)) (Z x i) 0)
    (hspan : ∀ x, Submodule.span ℝ (Set.range (Z x)) = ⊤)
    (O : Set X) (hO : IsOpen O) (hne : O.Nonempty) :
    ∃ words : Finset (List (VisitingLoops.Letter (J × ℝ))),
      ∀ x, ∃ w ∈ words, VisitingLoops.wordHomeomorph (flowGenerators flow) w x ∈ O := by
  apply VisitingLoops.exists_finite_visiting_words (flowGenerators flow) _ O hO hne
  intro x
  exact orbit_mem_nhds_of_spanning_flows (chart x) flow hzero hflow x (hchart x)
    (Z x) (hC1 x) (htime x) (hspan x)

end ChartedFlows

end FlowAnalysis.FlowAccessibility
