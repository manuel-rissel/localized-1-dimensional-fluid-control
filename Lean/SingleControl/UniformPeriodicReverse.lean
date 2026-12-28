module
public import SingleControl.UniformPeriodicPrepare

/-! # Restriction, reversal and injection with uniform high-order bounds -/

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
open PhysicalEnergyEvolution (norm_sq_hasDerivAt abs_real_inner_le_norm)
open PhysicalControlReachability (rhs)
open PhysicalForcedReference (Reference field)
open PhysicalTrajectoryUniqueness (derivativeBound_le_H3)
open EnergyApproximation (velocity memLp_family)
variable {δ H : ℝ} {p q w : SmoothField} {Y Z : ℝ → SmoothField}
variable {hl : 0 < l} {hle : l ≤ L} {hT : 0 < T} {s r : ℝ}
  {K : Set X} {ε η : ℝ}
variable {ι : Type} [Fintype ι] {W : ι → X}
open Energy.Torus (Driven)
open ControlFoundations.ScalarForcing.Coast (Affine Homogeneous ansatz time_mem)
open PhysicalPulseBounds (residualConstant)
variable {A : CanonicalLinearizedProjection.Family} {V : ℝ → SmoothField}
  {S N C : ℝ}
variable {P : Clock X (Parameters l L R T) T} {f g j : Family l L R T}
variable {U : Paths l L R T}

open Energy.Torus (reflect reflected field_reflect slide shifted_time field_slide)
variable {J : ℝ}

theorem Arc.reverse (h : Arc P A S N Y) :
    Arc P (reflect S A) S N (fun t => -Y (S-t)) := by
  refine ⟨h.driven.reverse,?_,?_⟩
  · intro t ht
    rw [map_neg,norm_neg]
    exact h.high _ (reflected ht)
  intro t ht
  rw [field_reflect]
  exact h.forced _ (reflected ht)

theorem Arc.initial (h : Arc P A S N Y) (hs : s ≤ S) : Arc P A s N Y :=
  ⟨h.driven.initial hs,fun _ ht => h.high _ (Icc_subset_Icc_right hs ht),
    fun _ ht => h.forced _ (Icc_subset_Icc_right hs ht)⟩

theorem Arc.tail (h : Arc P A S N Y) (hs : 0 ≤ s) :
    Arc P (slide s A) (S-s) N (fun t => Y (s+t)) := by
  refine ⟨h.driven.tail hs,fun _ ht => h.high _ (shifted_time hs ht),?_⟩
  intro t ht
  rw [field_slide]
  exact h.forced _ (shifted_time hs ht)

theorem Corrector.enlarge (h : Corrector K M S C Y U) (hc : C ≤ J) :
    Corrector K M S J Y U :=
  ⟨h.equation,fun _ hα q x hx t ht => (h.high _ hα q x hx t ht).trans hc⟩

def backwards (S : ℝ) (U : Paths l L R T) : Paths l L R T :=
  fun α q x t => U α q x (S-t)

theorem Corrector.forward (h : Corrector K M S C (fun t => -Y (S-t)) U) :
    Corrector K M S C Y (backwards S U) :=
  ⟨fun α q x => (h.equation α q x).forward,
    fun α hα q x hx _ ht => h.high α hα q x hx _ (reflected ht)⟩

theorem Corrector.initial (h : Corrector K M S C Y U) (hs : s ≤ S) :
    Corrector K M s C Y U :=
  ⟨fun α q x => (h.equation α q x).initial hs,
    fun α hα q x hx t ht => h.high α hα q x hx t (Icc_subset_Icc_right hs ht)⟩

def inserted (Q : C(ℝ,ℝ)) (s : ℝ) (U : Paths l L R T) (Z : ℝ → SmoothField) : Paths l L R T :=
  fun α q x t => U α q x (s+t) + Q α • Z t

theorem Corrector.inject {D : ℝ} {Q : C(ℝ,ℝ)} (h : Corrector K M S C Y U) (hs : 0 ≤ s)
    (hz : Homogeneous (S-s) (fun t => Y (s+t)) Z) (hD : 0 ≤ D)
    (hq : ∀ α, |α| ≤ M → |Q α| ≤ D)
    (hj : ∀ t ∈ Icc 0 (S-s), ‖realize 3 (Z t)‖ ≤ J) :
    Corrector K M (S-s) (C + D*J) (fun t => Y (s+t)) (inserted Q s U Z) := by
  refine ⟨fun α q x => ((h.equation α q x).tail hs).inject hz (Q α),?_⟩
  intro α hα q x hx t ht
  rw [inserted,map_add,map_smul]
  apply (norm_add_le _ _).trans
  rw [norm_smul,Real.norm_eq_abs]
  exact add_le_add (h.high α hα q x hx _ (shifted_time hs ht))
    (mul_le_mul (hq α hα) (hj t ht) (norm_nonneg _) hD)

theorem Prepared.lift {D : Set X} {V : Response} (h : Prepared L S C Y D η V)
    (h0 : 0 < l) (hf : ∀ α : ℝ, |α| ≤ M → ∀ q, ∀ x ∈ K, f α q x ∈ D) :
    Corrector K M S C Y (fun α (q : Parameters l L R T) x => V q.ν (f α q x)) :=
  ⟨fun _ _ _ => h.equation _ _,fun _ hα q x hx =>
    h.high _ ⟨h0.le.trans q.band.1,q.band.2⟩ _ (hf _ hα q x hx)⟩

end SingleControl.UniformPeriodic
