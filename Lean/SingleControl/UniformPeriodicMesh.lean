module
public import SingleControl.UniformPeriodicCell

/-! # Simulation of an auxiliary force by a finite list of available jumps -/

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

abbrev Paths (l L R T : ℝ) :=
  ℝ → Parameters l L R T → X → ℝ → SmoothField

def sample (V : Paths l L R T) (s : ℝ) : Family l L R T :=
  fun α q x => read (V α q x s)

variable {V : Paths l L R T}

structure Guides (P : Clock X (Parameters l L R T) T) (K : Set X) (M d H B : ℝ)
    (V : Paths l L R T) (Z : ℝ → SmoothField) : Prop where
  force : ∀ u ∈ Icc 0 d, Z u ∈ solenoidalFields
  high : ContinuousOn (fun u => realize 3 (Z u)) (Icc 0 d)
  available : ∀ u ∈ Icc 0 d, read (Z u) ∈ space P
  tracks : ∀ α : ℝ, |α| ≤ M → ∀ q : Parameters l L R T, ∀ x ∈ K,
    Track (q.ν / period^2) d H B (V α q x) Z

open PhysicalDriftLipschitz (lipschitzConstant)

def Small (L H η d : ℝ) (Z : ℝ → SmoothField) :=
  ∀ s ∈ Icc 0 d, ∀ t ∈ Icc 0 η, s+t ≤ d →
    ‖realize 3 (t • Z s)‖ ≤ 1 ∧
      lipschitzConstant 0 L (H+1) * ‖realize 3 (t • Z s)‖ +
        ‖realize 0 (Z (s+t)) - realize 0 (Z s)‖ ≤ 1

theorem Guides.step (h : Guides (clock hl hle hT R W) K M (b-a) H B V Z)
    (hK : IsCompact K) (hM : 0 < M) (hδ : 0 < δ) (hH : 0 ≤ H)
    (hsmall : Small (L/period^2) H η (b-a) Z)
    (hw : Window T a b) (hs : s ∈ Icc a b) (ht : t ∈ Ioc s b) (hd : t-s < η) :
    Moves (clock hl hle hT R W) K M s t (sample V (s-a)) (sample V (t-a))
      (rate (H+1) δ * (t-s)) (charge δ (B+1) s t) := by
  have hi : s-a ∈ Icc 0 (b-a) := ⟨sub_nonneg.mpr hs.1,sub_le_sub_right hs.2 a⟩
  have he : s-a+(t-s) ≤ b-a := by linarith [ht.2]
  have hst : Window T s t := ⟨hw.1.trans hs.1,ht.1,ht.2.trans hw.2.2⟩
  apply Moves.step hK hM hst (h.available _ hi) (ContinuousMap.const ℝ (t-s))
  intro α hα q x hx y
  have hν : q.ν/period^2 ∈ Icc 0 (L/period^2) :=
    ⟨div_nonneg (hl.le.trans q.band.1) (sq_nonneg _),
      div_le_div_of_nonneg_right q.band.2 (sq_nonneg _)⟩
  have hc := corrected_track (h.tracks α hα q x hx) h.force hν hi he
    (fun u hu => hsmall _ hi _ (Icc_subset_Icc_right hd.le hu)
      ((add_le_add le_rfl hu.2).trans he))
  exact cell hl q hst hH hδ hc y

theorem Guides.mesh (h : Guides (clock hl hle hT R W) K M (b-a) H B V Z)
    (hK : IsCompact K) (hM : 0 < M) (hδ : 0 < δ) (hH : 0 ≤ H)
    (hw : Window T a b) :
    Moves (clock hl hle hT R W) K M a b (sample V 0) (sample V (b-a))
      (rate (H+1) δ * (b-a)) (charge δ (B+1) a b) := by
  obtain ⟨η,hη,he⟩ := freeze_control (sub_nonneg.mpr hw.2.1.le) h.high
    (div_nonneg (hl.le.trans hle) (sq_nonneg period)) hH
  have hs := Moves.subdivide (clock hl hle hT R W) K M (fun s => sample V (s-a))
    (e := fun s t => rate (H+1) δ * (t-s)) (c := charge δ (B+1))
    hw.2.1.le hw.2.2 (fun _ => by simp) (charge_zero _ _)
    (fun _ _ _ _ _ _ => by ring)
    (fun _ hs _ hr _ ht => charge_add _ _ (hw.1.trans hs.1) hr.1 ht.1 (ht.2.trans hw.2.2))
    (fun _ _ _ ht => mul_nonneg (rate_nonneg (by positivity) hδ) (sub_nonneg.mpr ht.1))
    (fun _ _ _ ht => charge_nonneg hδ _ ht.1)
    hη (fun _ hs _ ht => h.step hK hM hδ hH (η := η) he hw hs ht)
  rwa [sub_self] at hs

end SingleControl.UniformPeriodic
