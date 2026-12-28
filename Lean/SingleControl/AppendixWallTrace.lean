module
public import SingleControl.ConeDataStability

/-! # A locally Lipschitz endpoint map on the full tangential trace dual -/

@[expose] public noncomputable section
namespace SingleControl.AppendixWall
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff Topology InnerProductSpace

open SingleControl.Cone.Rough
variable {Ω Γ : Set Plane} {K ν T M : ℝ} {x : H Ω} {Z : ℝ → H Ω}

/-- The inherited time norm is the trace-dual norm in Riesz coordinates. -/
abbrev TraceData (Ω : Set Plane) (T : ℝ) :=
  {g : Lp (H1 Ω) 2 (time T) // TraceInput Ω T g}

theorem dual_norm (g : H1 Ω) : ‖dualInput Ω g‖ = ‖g‖ :=
  (dualInput Ω).norm_map _

private theorem local_estimate {E J : Type} [NormedAddCommGroup E] [NormedAddCommGroup J]
    {S : Set E} {A : Set J} (f : S → A)
    (h : ∀ B : ℝ, ∃ C : ℝ, 0 < C ∧
      ∀ i j : S, ‖j.val‖ ≤ B → ‖(f i).val-(f j).val‖ ≤ C * ‖i.val-j.val‖) :
    LocallyLipschitz f := by
  intro g
  let B := ‖g.val‖ + 1
  obtain ⟨C,hC,h⟩ := h B
  have hc : Continuous (fun q : S => ‖q.val‖) := continuous_subtype_val.norm
  have hN : {q : S | ‖q.val‖ < B} ∈ 𝓝 g :=
    hc.continuousAt (gt_mem_nhds (show ‖g.val‖ < B from lt_add_one _))
  refine ⟨⟨C,hC.le⟩,_,hN,?_⟩
  refine LipschitzOnWith.of_dist_le_mul ?_
  intro i _ j hj
  change dist (f i).val (f j).val ≤ C * dist i.val j.val
  rw [dist_eq_norm,dist_eq_norm]
  exact h i j (le_of_lt hj)

/-- The solution and uniqueness quantifiers refer to the full integrated
velocity equation. The endpoint map is locally Lipschitz in the dual norm.
The fixed drift may be any essentially bounded measurable field. -/
theorem diag_estimate (dom : Domain Ω Γ) (hν : 0 < ν) (hT : 0 < T)
    (l : VelocityInterpolation Ω K) (hx : x ∈ Solenoidal Ω)
    (hz : Velocity T M Z) (hM : 0 ≤ M) (f : Lp (H Ω) 2 (time T)) :
    ∃ R : TraceData Ω T → Solenoidal Ω,
      (∀ B : ℝ, ∃ C : ℝ, 0 < C ∧ ∀ i j : TraceData Ω T, ‖j.val‖ ≤ B →
        ‖(R i).val-(R j).val‖ ≤ C * ‖i.val-j.val‖) ∧
      ∀ g : TraceData Ω T, ∃ (w : V Ω T) (U : ℝ → H Ω), Solution l ν x Z f g.val w U ∧
      (R g).val = U T ∧
      ∀ (v : V Ω T) (W : ℝ → H Ω), Solution l ν x Z f g.val v W → EqOn U W (Icc 0 T) ∧ w = v := by
  choose w U hu using fun g : TraceData Ω T => solve dom hν hT l hx hz hM f g.property
  have ht (g) : U g T ∈ Solenoidal Ω := by
    obtain ⟨_,_,_,_,_,hs⟩ := hu g
    exact hs.tangent T (right_mem_Icc.mpr hT.le)
  let R := fun g => (⟨U g T,ht g⟩ : Solenoidal Ω)
  refine ⟨R,?_,fun g => ⟨w g,U g,hu g,rfl,fun _ _ h => (hu g).unique h dom hν hz hM⟩⟩
  intro B
  obtain ⟨C,hC,h⟩ := trace_continuity dom hν hT.le l x M B hM f
  refine ⟨C,hC,fun i j hj => ?_⟩
  have h₁ := h Z hz _ _ hj _ _ _ _ (hu i) (hu j) T (right_mem_Icc.mpr hT.le)
  exact (le_add_of_nonneg_right (norm_nonneg (w i - w j))).trans h₁

theorem diag_continuity (dom : Domain Ω Γ) (hν : 0 < ν) (hT : 0 < T)
    (l : VelocityInterpolation Ω K) (hx : x ∈ Solenoidal Ω)
    (hz : Velocity T M Z) (hM : 0 ≤ M) (f : Lp (H Ω) 2 (time T)) :
    ∃ R : TraceData Ω T → Solenoidal Ω, LocallyLipschitz R ∧
      ∀ g : TraceData Ω T, ∃ (w : V Ω T) (U : ℝ → H Ω), Solution l ν x Z f g.val w U ∧
      (R g).val = U T ∧
      ∀ (v : V Ω T) (W : ℝ → H Ω), Solution l ν x Z f g.val v W → EqOn U W (Icc 0 T) ∧ w = v := by
  obtain ⟨R,hH,h⟩ := diag_estimate dom hν hT l hx hz hM f
  refine ⟨R,?_,h⟩
  exact local_estimate (S := {g : Lp (H1 Ω) 2 (time T) | TraceInput Ω T g})
    (A := {v : H Ω | v ∈ Solenoidal Ω}) R hH

end SingleControl.AppendixWall
