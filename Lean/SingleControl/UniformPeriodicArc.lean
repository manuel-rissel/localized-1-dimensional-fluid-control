module
public import SingleControl.UniformPeriodicPassage

/-! # A rapid segment followed in the uniform closure -/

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

def stamp (δ : ℝ) (Y : ℝ → SmoothField) (U : Paths l L R T) (s : ℝ) : Family l L R T :=
  fun α q x => δ⁻¹ • read (Y s) + read (U α q x s)

structure Arc (P : Clock X (Parameters l L R T) T)
    (A : CanonicalLinearizedProjection.Family) (S N : ℝ) (Y : ℝ → SmoothField) : Prop where
  driven : Driven A S Y
  high : ∀ t ∈ Icc 0 S, ‖realize 3 (Y t)‖ ≤ N
  forced : ∀ t ∈ Icc 0 S, read (field A t) ∈ space P

structure Corrector (K : Set X) (M S C : ℝ) (Y : ℝ → SmoothField)
    (U : Paths l L R T) : Prop where
  equation : ∀ α (q : Parameters l L R T) x, Affine (q.ν/period^2) S Y (U α q x)
  high : ∀ α : ℝ, |α| ≤ M → ∀ q x, x ∈ K → ∀ t ∈ Icc 0 S, ‖realize 3 (U α q x t)‖ ≤ C

def height (δ N C : ℝ) := (N+δ*C)/δ

def loss (L C : ℝ) := residualConstant 0 (L/period^2) C

theorem Arc.guides (h : Arc (clock hl hle hT R W) A S N Y)
    (hv : Corrector K M S C Y U) (hδ : 0 < δ) :
    Guides (clock hl hle hT R W) K M (δ*S) (height δ N C) (loss L C)
      (fun α q x => ansatz Y (U α q x) δ) (action A δ) := by
  refine ⟨fun t ht => solenoidalFields.smul_mem _ (h.driven.force _ (time_mem hδ ht)),
    action_continuous h.driven hδ 3,?_,?_⟩
  · intro t ht
    rw [action,map_smul]
    exact (space (clock hl hle hT R W)).smul_mem _ (h.forced _ (time_mem hδ ht))
  intro α hα q x hx
  have hn := hl.trans_le q.band.1
  have hν : q.ν / period^2 ∈ Icc 0 (L/period^2) :=
    ⟨div_nonneg hn.le (sq_nonneg _),div_le_div_of_nonneg_right q.band.2 (sq_nonneg _)⟩
  exact driven_track h.driven (hv.equation _ _ _) hν hδ h.high (hv.high _ hα q x hx)

theorem Arc.run (h : Arc (clock hl hle hT R W) A S N Y)
    (hv : Corrector K M S C Y U) (hK : IsCompact K) (hM : 0 < M)
    (hδ : 0 < δ) (hH : 0 ≤ height δ N C) (hS : 0 ≤ S)
    (ha : 0 ≤ a) (hb : b ≤ T) (he : b-a = δ*S) :
    Passage (clock hl hle hT R W) K M δ (height δ N C) (loss L C)
      a b (stamp δ Y U 0) (stamp δ Y U S) := by
  rcases hS.eq_or_lt with h0|hpos
  · rw [← h0,mul_zero] at he
    rw [← h0,sub_eq_zero.mp he]
    exact Passage.refl _ _
  have hw : Window T a b := ⟨ha,sub_pos.mp (he.symm ▸ mul_pos hδ hpos),hb⟩
  have hg := h.guides hv hδ
  rw [← he] at hg
  have hh := hg.mesh hK hM hδ hH hw
  have hstart : sample (fun α q x => ansatz Y (U α q x) δ) 0 = stamp δ Y U 0 := by
    funext α q x
    simp only [sample,ansatz,zero_div,map_add,map_smul,stamp]
  have hend : sample (fun α q x => ansatz Y (U α q x) δ) (b-a) = stamp δ Y U S := by
    funext α q x
    simp only [sample,ansatz,he,mul_div_cancel_left₀ _ hδ.ne',map_add,map_smul,stamp]
  rw [hstart,hend] at hh
  exact hh

end SingleControl.UniformPeriodic
