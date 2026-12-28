module
public import SingleControl.UniformPeriodicStroke

/-! # Direct profile availability and uniform short-time displacement -/

@[expose] public noncomputable section
namespace SingleControl.UniformPeriodic
open Set Filter MeasureTheory FlowAnalysis ControlFoundations ControlFoundations.Registry
open ControlFoundations.ForcedEvolution (phase)
open ControlFoundations.PhysicalObservations (realization realization_realize physical)
open PhysicalPhaseSpace (smoothStates solenoidalFields mem_smoothStates_iff)
open RealSmoothSobolev (SmoothField realize smooth periodic)
open TorusSobolev (Sobolev)
open UniformReturn
open scoped Topology ContDiff
attribute [local irreducible] TorusSobolev.HasOrder
variable {ν T R B M t d a b c l L : ℝ} {x y z : X} {F G : ℝ → L2}
variable {ι : Type} [Fintype ι] {W : ι → X} {u v : ℝ → ι → ℝ → ℝ}
  {f g : Family l L R T}
open PhysicalEnergyEvolution (norm_sq_hasDerivAt abs_real_inner_le_norm)
open PhysicalControlReachability (rhs)
open PhysicalForcedReference (Reference field)
open PhysicalTrajectoryUniqueness (derivativeBound_le_H3)
open EnergyApproximation (velocity memLp_family)
variable {δ H : ℝ} {p q w : SmoothField} {Y Z : ℝ → SmoothField}
variable {K : Set X} {ε η : ℝ}

open PhysicalPulseBounds (residualConstant)

theorem net (hK : IsCompact K) (hη : 0 < η) :
    ∃ N : ℝ, 0 ≤ N ∧ ∀ x ∈ K, ∃ p : SmoothField, ∃ hp : p ∈ solenoidalFields,
      dist x (state p hp) < η ∧ ‖realize 3 p‖ ≤ N := by
  obtain ⟨A,ha,hb⟩ := Metric.totallyBounded_iff.mp hK.totallyBounded _ (half_pos hη)
  choose p hp hd using fun x : X => approximate x (half_pos hη)
  obtain ⟨N,hN⟩ := (ha.image (fun x => realize 3 (p x))).isBounded.exists_norm_le
  refine ⟨max N 0,le_max_right _ _,fun x hx => ?_⟩
  obtain ⟨z,hz,hxz⟩ := mem_iUnion₂.mp (hb hx)
  exact ⟨p z,hp z,(dist_triangle _ z _).trans_lt
    ((add_lt_add (Metric.mem_ball.mp hxz) (hd z)).trans_eq (add_halves η)),
    (hN _ (mem_image_of_mem _ hz)).trans (le_max_left _ _)⟩

theorem scale_tolerance (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ H B C : ℝ, ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t < δ →
      Real.sqrt (Real.exp (rate H t * t) * (η^2 + 2*t*(t*B^2 + C))) + η < ε := by
  let η := ε / (Real.sqrt (Real.exp 1) + 2)
  have hn : 0 < η := by unfold η; positivity
  refine ⟨η,hn,fun H B C => ?_⟩
  let F := fun t : ℝ => Real.sqrt (Real.exp ((4 * (embedding * H) + 1)*t + 1) *
    (η^2 + 2*t*(t*B^2 + C))) + η
  have hF : Continuous F := by unfold F; fun_prop
  have he : F 0 < ε := by
    simp only [F,zero_mul,mul_zero,add_zero,zero_add,Real.sqrt_mul (Real.exp_pos _).le,
      Real.sqrt_sq hn.le]
    have hh : η * (Real.sqrt (Real.exp 1) + 2) = ε :=
      div_mul_cancel₀ _ (by positivity)
    linarith
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.mp (hF.continuousAt.eventually (gt_mem_nhds he))
  refine ⟨δ,hδ,fun t ht htd => ?_⟩
  rw [rate,add_mul,inv_mul_cancel₀ ht.ne']
  apply hd
  rwa [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos ht]

theorem direct {D : ι → ℝ} (hl : 0 < l) (hw : w ∈ solenoidalFields)
    (hD : physical w = ∑ i, D i • view (W i)) (hK : IsCompact K)
    (hM : 0 < M) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a b, Window T a b → b-a < δ → ∀ g, Ramp a b g →
      ∀ α : ℝ, |α| ≤ M → ∀ q : Parameters l L R T, ∀ x ∈ K, ∀ y,
      End q.ν a b (drive q.F W (stroke D g α)) x y →
      dist y (x + α • state w hw) < ε := by
  obtain ⟨η,hη,hr⟩ := scale_tolerance hε
  obtain ⟨N,hN,hn⟩ := net hK hη
  let H := N + M*‖realize 3 w‖
  have hH : 0 ≤ H := add_nonneg hN (mul_nonneg hM.le (norm_nonneg _))
  obtain ⟨δ,hδ,h⟩ := hr H (residualConstant 0 (L/period^2) H) ((R/period)^2/period^2)
  refine ⟨δ,hδ,fun a b hab hδ' g hg α hα q x hx y hy => ?_⟩
  obtain ⟨p,hp,hxp,hp'⟩ := hn x hx
  have he := stroke_error hl hab hg hD hα hp hw hH (add_le_add hp' le_rfl) q hy
  have hh := he.trans (mul_le_mul_of_nonneg_left
    (add_le_add (pow_le_pow_left₀ dist_nonneg hxp.le 2) le_rfl) (Real.exp_pos _).le)
  apply (dist_triangle _ (state p hp + α • state w hw) _).trans_lt
  apply lt_of_le_of_lt _ (h (b-a) (sub_pos.mpr hab.2.1) hδ')
  refine add_le_add (Real.le_sqrt_of_sq_le hh) ?_
  rw [dist_add_right,dist_comm]
  exact hxp.le

theorem short (hl : 0 < l) (K : Set X) (hK : IsCompact K) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a b, Window T a b → b-a < δ →
      ∀ q : Parameters l L R T, ∀ x ∈ K, dist (idle hl a b q x) x < ε := by
  have hd : physical 0 = ∑ i : Fin 0, (0 : ℝ) • view ((0 : Fin 0 → X) i) := by
    rw [← realization_realize 0,map_zero,map_zero,Finset.sum_of_isEmpty]
  obtain ⟨δ,hδ,h⟩ := direct (L := L) (R := R) (T := T) hl
    solenoidalFields.zero_mem (W := (0 : Fin 0 → X)) (D := 0) hd hK zero_lt_one hε
  refine ⟨δ,hδ,fun a b hab he q x hx => ?_⟩
  obtain ⟨g,hg⟩ := ramp hab.2.1
  have hh := h a b hab he g hg 0 (by norm_num) q x hx (idle hl a b q x)
    ((idle_end hl hab q x).congr (by intro t _; rw [drive,Finset.sum_of_isEmpty,add_zero]))
  simpa only [zero_smul,add_zero] using hh

end SingleControl.UniformPeriodic
