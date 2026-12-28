module
public import SingleControl.InteriorBridgeProbes

/-! # Matching an arbitrary finite list of interior velocities -/

@[expose] public noncomputable section
namespace SingleControl.InteriorBridge
open Metric Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar.Interior Planar.Interior.Tests
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ D : Set Plane} {ι : Type} [Fintype ι] {x : ι → Plane} {r : ℝ}

omit [Fintype ι] in
/-- A test stream localized at a single point, harmonic on all the averaging balls. -/
theorem Excise.one_value [DecidableEq ι] (h : Excise Ω D x r) (i : ι) (y : Plane) :
    ∃ v : Plane → ℝ, ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ Ω ∧
      (∀ z ∈ holes x r, planarLap v z = 0) ∧
        (fun j => Extension.field v (x j)) = Pi.single i y := by
  have hr := h.pos
  have h₁ : r < 2*r := by linarith
  have h₂ : 2*r < 3*r := by linarith
  obtain ⟨v,hv,hc,hs,hh,he⟩ := affine_test (x := x i) isOpen_ball hr h₁
    (closedBall_subset_ball h₂) y
  have ht := hs.trans ball_subset_closedBall
  have ha (j : ι) (hj : i ≠ j) (z : Plane) (hz : z ∈ closedBall (x j) r) : z ∉ tsupport v :=
    fun hv' => h.away hj (ht hv') hz
  refine ⟨v,hv,hc,ht.trans (h.inside i),?_,?_⟩
  · intro z hz
    obtain ⟨j,hj⟩ := mem_iUnion.mp hz
    by_cases hji : i = j
    · subst j
      exact hh z hj
    exact image_eq_zero_of_notMem_tsupport (fun e => ha j hji z hj (planarLap_support v e))
  funext j
  by_cases hj : i = j
  · subst j
    rwa [Pi.single_eq_same]
  rw [Pi.single_eq_of_ne (Ne.symm hj)]
  simp [Extension.field,fderiv_of_notMem_tsupport ℝ (ha j hj _ (mem_closedBall_self hr.le))]

def evaluate (dom : Domain Ω Γ) (D : Set Plane) (x : ι → Plane) (hx : ∀ i, x i ∈ Ω) :
    tests dom D →ₗ[ℝ] (ι → Plane) :=
  LinearMap.pi (fun i => vectorEquiv.symm.toLinearEquiv.toLinearMap.comp
    (evaluation (x i) (subset_closure (hx i))))

omit [Fintype ι] in
theorem evaluate_apply (dom : Domain Ω Γ) (hx : ∀ i, x i ∈ Ω) (u : tests dom D) (i : ι) :
    evaluate dom D x hx u i = field u (x i) := (field_eq u _).symm

/-- Arbitrary simultaneous point values for a single four-moment test field. -/
theorem finite_values (dom : Domain Ω Γ) (hD : IsOpen D) (hs : D ⊆ Ω) (hne : D.Nonempty)
    (hx : ∀ i, x i ∈ Ω) (hin : Function.Injective x) :
    Function.Surjective (evaluate dom D x hx) := by
  classical
  obtain ⟨r,h⟩ := excise dom.isOpen hD hne hx hin
  obtain ⟨P⟩ := probes dom h
  let B := evaluate dom D x hx
  intro y
  change y ∈ B.range
  apply (FlowAnalysis.Separation.mem_iff_all_annihilators_vanish B.range
    B.range.closed_of_finiteDimensional y).mpr
  intro L hL
  have hu (u : tests dom D) : L (fun i => field u (x i)) = 0 :=
    hL _ ⟨u,funext (evaluate_apply dom hx u)⟩
  have he : y = ∑ i, Pi.single i (y i) := by
    funext j
    rw [Finset.sum_apply,Fintype.sum_pi_single]
  rw [he,map_sum]
  apply Finset.sum_eq_zero
  intro i _
  obtain ⟨v,hv,hc,ht,hh,hval⟩ := h.one_value i (y i)
  rw [← hval]
  exact P.vanish L hD hs h hu hv hc ht hh

/-- Both admissible fields and their midpoint take the prescribed point values.
Any further finite list of linear measurements of that midpoint is retained. -/
theorem two_fields (dom : Domain Ω Γ) (hD : IsOpen D) (hs : D ⊆ Ω) (hne : D.Nonempty)
    (hx : ∀ i, x i ∈ Ω) (hin : Function.Injective x) (y : ι → Plane)
    {Z : Type} [AddCommGroup Z] [Module ℝ Z] [FiniteDimensional ℝ Z]
    (L : tests dom D →ₗ[ℝ] Z) :
    ∃ w u v : tests dom D, B u u ∈ tests dom D ∧ B v v ∈ tests dom D ∧
      u + v = w + w ∧ L u = L w ∧ L v = L w ∧
      ∀ i, field w (x i) = y i ∧ field u (x i) = y i ∧ field v (x i) = y i := by
  obtain ⟨w,hw⟩ := finite_values dom hD hs hne hx hin y
  obtain ⟨u,v,hu,hv,he,hu',hv'⟩ :=
    admissible_midpoint dom hD hs hne (L.prod (evaluate dom D x hx)) w
  have hu₁ : L u = L w := congrArg Prod.fst hu'
  have hv₁ : L v = L w := congrArg Prod.fst hv'
  have hu₂ : evaluate dom D x hx u = evaluate dom D x hx w := congrArg Prod.snd hu'
  have hv₂ : evaluate dom D x hx v = evaluate dom D x hx w := congrArg Prod.snd hv'
  refine ⟨w,u,v,hu,hv,he,hu₁,hv₁,fun i => ?_⟩
  have ev {q : tests dom D} (hq : evaluate dom D x hx q = y) : field q (x i) = y i :=
    (evaluate_apply dom hx q i).symm.trans (congrFun hq i)
  exact ⟨ev hw,ev (hu₂.trans hw),ev (hv₂.trans hw)⟩

end SingleControl.InteriorBridge
