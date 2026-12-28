module

public import SingleControl.EnergyTorusInsert

/-! # The torus graph at all orders along smoothly forced Euler arcs -/

@[expose] public noncomputable section
namespace SingleControl.Energy.Torus
open Set Filter MeasureTheory FlowAnalysis ControlFoundations Planar.FourierControl
open RealSmoothSobolev (SmoothField realize smooth periodic)
open PhysicalPhaseSpace (solenoidalFields)
open PhysicalMean (physicalMean)
open TorusSobolev (Sobolev)
open ControlFoundations.PhysicalObservations (strong mem_strong_iff)
open scoped Topology ContDiff
attribute [local irreducible] TorusSobolev.HasOrder
set_option maxHeartbeats 1500000

open CoreTransportSobolev (projectedMixed)
open ScalarForcing.Coast

open Planar.TorusCriterion (homogeneous_of_affine linear_of_restrict restrict_linear
  smooth_at_end linear_bound)
open CanonicalLinearizedProjection (Family)
variable {F : Family} {Y W V : ℝ → SmoothField} {s S ν : ℝ}

theorem smooth_homogeneous (hS : 0 < S) (hy : Driven F S Y)
    {v : SmoothField} (hv : v ∈ solenoidalFields) :
    ∃ W : ℝ → SmoothField, Homogeneous S Y W ∧ W 0 = v := by
  have h := affine (ConstructedSmoothEvolution.smoothForce 1 zero_lt_one) zero_le_one hS hy
  obtain ⟨U,hu,hi⟩ := h _ hv
  obtain ⟨V,hv,hi'⟩ := h _ solenoidalFields.zero_mem
  exact ⟨_, homogeneous_of_affine hu hv,by simp [hi,hi']⟩

theorem smooth_evolution (hy : Driven F S Y) (hs : s ∈ Ico (0:ℝ) S)
    {v : SmoothField} (hv : v ∈ solenoidalFields) :
    ∃ W, Linearized Y s S W ∧ W s = v := by
  obtain ⟨W,hW,h0⟩ := smooth_homogeneous (sub_pos.mpr hs.2) (hy.tail hs.1) hv
  exact ⟨_,linear_of_restrict hW,by simpa using h0⟩

theorem mean_transport (hy : Driven F S Y) (hs : s ∈ Icc (0:ℝ) S) (hw : Linearized Y s S W) :
    physicalMean (W S) = physicalMean (W s) := by
  have hh := ScalarForcing.homogeneous_mean (sub_nonneg.mpr hs.2) (hy.tail hs.1).sol
    (restrict_linear hw)
  simpa only [add_sub_cancel,add_zero] using hh

open DerivativeEnergyNorm

/-- A common continuity estimate for every pair of solutions. -/
theorem estimate (m : ℕ) (hy : Driven F S Y) (hs : s ∈ Icc (0:ℝ) S) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ U V, Linearized Y s S U → Linearized Y s S V →
      dist (realize m (U S)) (realize m (V S)) ≤
        C * dist (realize m (U s)) (realize m (V s)) := by
  have sub := Icc_subset_Icc_left (b := S) hs.1
  obtain ⟨M,hb⟩ := isCompact_Icc.exists_bound_of_continuousOn (hy.background.cont (m+3))
  have hM := (norm_nonneg _).trans (hb s hs)
  let E := Real.exp (2 * HigherEnergyEvolution.backgroundCoefficient m M * (S-s))
  have hE : 0 ≤ E := (Real.exp_pos _).le
  refine ⟨Real.sqrt E * comparisonConstant m,
    mul_nonneg (Real.sqrt_nonneg _) (comparisonConstant_nonneg _),?_⟩
  intro U V hu hv
  have h := linear_bound m (hu.sub hv) hs.2 (fun t ht => hy.sol t (sub ht))
    hM fun t ht => hb _ (sub ht)
  rw [dist_eq_norm,dist_eq_norm,← map_sub,← map_sub,mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (energyNorm_le m _) (Real.sqrt_nonneg E))
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (energyNorm_nonneg _ _))).mp
  rw [mul_pow,Real.sq_sqrt hE]
  exact h


theorem smooth_pair (m : ℕ) (hy : Driven F S Y) (hs : s ∈ Icc (0:ℝ) S)
    {u : SmoothField} (hu : u ∈ solenoidalFields) (hz : physicalMean u = 0) :
    ∃ W, Linearized Y s S W ∧ W s = u ∧
      (realize m u,realize m (W S)) ∈ Graph m Y s S := by
  have hex : ∃ W, Linearized Y s S W ∧ W s = u := by
    rcases hs.2.eq_or_lt with rfl | hlt
    · exact smooth_at_end Y _ hu
    exact smooth_evolution hy ⟨hs.1,hlt⟩ hu
  obtain ⟨W,hw,hi⟩ := hex
  have h0 : physicalMean (W s) = 0 := by rw [hi,hz]
  exact ⟨W,hw,hi,subset_closure ⟨W,hw,h0,(mean_transport hy hs hw).trans h0,by rw [hi]⟩⟩

private theorem pair_bounds {A : Type} [MetricSpace A] {C : ℝ} {P : Set (A × A)}
    (h : ∀ p ∈ P, ∀ q ∈ P, dist p.2 q.2 ≤ C * dist p.1 q.1)
    {x y x' y' : A} (hp : (x,y) ∈ closure P) (hq : (x',y') ∈ closure P) :
    dist y y' ≤ C * dist x x' := by
  refine closure_minimal (s := P) (t := {p : A × A | dist p.2 y' ≤ C * dist p.1 x'}) ?_
    (isClosed_le (continuous_snd.dist continuous_const)
      (continuous_const.mul (continuous_fst.dist continuous_const))) hp
  intro p hp
  refine closure_minimal (s := P) (t := {q : A × A | dist p.2 q.2 ≤ C * dist p.1 q.1}) ?_
    (isClosed_le (continuous_const.dist continuous_snd)
      (continuous_const.mul (continuous_const.dist continuous_fst))) hq
  exact fun q hq => h p hp q hq

theorem graph_estimate (m : ℕ) (hy : Driven F S Y) (hs : s ∈ Icc (0:ℝ) S) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y x' y' : Sobolev (m:ℝ), (x,y) ∈ Graph m Y s S →
      (x',y') ∈ Graph m Y s S → dist y y' ≤ C * dist x x' := by
  obtain ⟨C,hC,h⟩ := estimate m hy hs
  refine ⟨C,hC,?_⟩
  intro x y x' y' hp hp'
  unfold Graph at hp hp'
  refine pair_bounds ?_ hp hp'
  rintro _ ⟨U,hu,_,_,rfl⟩ _ ⟨V,hv,_,_,rfl⟩
  exact h U V hu hv

/-- The closed solution graph in Definition 4.1 has exactly one value
on every input in the full order-m phase. -/
theorem linearized_evolution (m : ℕ) (hy : Driven F S Y) (hs : s ∈ Icc (0:ℝ) S)
    (x : (Sobolev (m:ℝ))) (hx : x ∈ (strong m).topologicalClosure) :
    ∃! y, (x,y) ∈ Graph m Y s S := by
  obtain ⟨C,hC,hbound⟩ := graph_estimate m hy hs
  obtain ⟨u,hu,ht⟩ := mem_closure_iff_seq_limit.mp
    (show x ∈ closure (strong m : Set (Sobolev (m:ℝ))) from hx)
  have hex (n : ℕ) : ∃ y, (u n,y) ∈ Graph m Y s S := by
    obtain ⟨v,hv,hμ,he⟩ := (mem_strong_iff m _).mp (hu n)
    obtain ⟨W,_,_,hp⟩ := smooth_pair m hy hs hv hμ
    exact ⟨_,he ▸ hp⟩
  choose y hy' using hex
  have hc : CauchySeq y := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp ht.cauchySeq (ε/(C+1)) (by positivity)
    refine ⟨N,fun n hn k hk => ?_⟩
    refine (hbound _ _ _ _ (hy' n) (hy' k)).trans_lt ?_
    rw [mul_comm]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
      dist_nonneg) ((lt_div_iff₀ (by positivity : 0 < C+1)).mp (hN n hn k hk))
  let _ : CompleteSpace (Sobolev (m:ℝ)) := TorusSobolev.completeSpace_of_nonneg (Nat.cast_nonneg m)
  obtain ⟨v,hv⟩ := cauchySeq_tendsto_of_complete hc
  have hp : (x,v) ∈ Graph m Y s S :=
    isClosed_closure.mem_of_tendsto (ht.prodMk_nhds hv) (Eventually.of_forall hy')
  refine ⟨v,hp,fun w hw => ?_⟩
  have hh := hbound _ _ _ _ hw hp
  simpa using hh

end SingleControl.Energy.Torus
