module
public import SingleControl.UniformPeriodicReverse

/-! # The changing leading velocity at entry, turn and exit -/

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

theorem Arc.turn (h : Arc (clock hl hle hT R W) A S N Y)
    (hv : Corrector K M S C (fun t => -Y (S-t)) U)
    (hK : IsCompact K) (hM : 0 < M) (hδ : 0 < δ)
    (hh : 0 ≤ height δ N C) (hS : 0 < S)
    (h₀ : read (Y 0) ∈ space (clock hl hle hT R W))
    (h₁ : read (Y S) ∈ space (clock hl hle hT R W))
    (ha : 0 ≤ a) (hb : b ≤ T) (he : b-a = δ*S) :
    Passage (clock hl hle hT R W) K M δ (height δ N C) (loss L C)
      a b (sample U 0) (stamp δ Y (backwards S U) 0) := by
  have hab : a ≤ b := sub_nonneg.mp (he.symm ▸ (mul_pos hδ hS).le)
  have hrev := h.reverse.run hv hK hM hδ hh hS.le ha hb he
  have hin := hrev.prepend (f := sample U 0) hh hδ ha hab hb hK hM h₁
    (ContinuousMap.const ℝ (-δ⁻¹)) (by
      intro α q x
      simp only [stamp,sample,sub_zero,map_neg,smul_neg,ContinuousMap.const_apply,neg_smul]
      rw [add_comm])
  apply hin.append hh hδ ha hab hb hK hM h₀ (ContinuousMap.const ℝ (2 * δ⁻¹))
  intro α q x
  simp only [stamp,backwards,sub_zero,sub_self,map_neg,smul_neg,ContinuousMap.const_apply]
  rw [two_mul,add_smul]
  abel

theorem Arc.inward (h : Arc (clock hl hle hT R W) A S N Y)
    (hv : Corrector K M S C (fun t => -Y (S-t)) U)
    (hK : IsCompact K) (hM : 0 < M) (hδ : 0 < δ)
    (hh : 0 ≤ height δ N C) (hS : 0 < S) (hs : s ∈ Icc 0 S)
    (h₀ : read (Y 0) ∈ space (clock hl hle hT R W))
    (h₁ : read (Y S) ∈ space (clock hl hle hT R W))
    (ha : 0 ≤ a) (hb : b ≤ T) (he : b-a = δ*(S+s)) :
    Passage (clock hl hle hT R W) K M δ (height δ N C) (loss L C)
      a b (sample U 0) (stamp δ Y (backwards S U) s) := by
  let r := a+δ*S
  have har : a ≤ r := le_add_of_nonneg_right (mul_pos hδ hS).le
  have her : r-a = δ*S := add_sub_cancel_left _ _
  have hrb : b-r = δ*s := by rw [mul_add] at he; linarith only [he,her]
  have hle' : r ≤ b := sub_nonneg.mp (hrb.symm ▸ mul_nonneg hδ.le hs.1)
  have hrev := h.turn hv hK hM hδ hh hS h₀ h₁ ha (hle'.trans hb) her
  have hout := (h.initial hs.2).run (hv.forward.initial hs.2) hK hM hδ hh hs.1
    (ha.trans har) hb hrb
  exact hrev.trans hout hh hδ ha har hle' hb

def inject (Q : C(ℝ,ℝ)) (f : Family l L R T) (z : X) : Family l L R T :=
  fun α q x => f α q x + Q α • z

theorem Arc.outward {D J : ℝ} {Q : C(ℝ,ℝ)} (h : Arc (clock hl hle hT R W) A S N Y)
    (hv : Corrector K M S C (fun t => -Y (S-t)) U)
    (hK : IsCompact K) (hM : 0 < M) (hδ : 0 < δ)
    (hD : 0 ≤ D) (hq : ∀ α, |α| ≤ M → |Q α| ≤ D)
    (hh : 0 ≤ height δ N (C + D*J)) (hs : s ∈ Icc 0 S)
    (h₁ : read (Y S) ∈ space (clock hl hle hT R W))
    (hz : Homogeneous (S-s) (fun t => Y (s+t)) Z)
    (hj : ∀ t ∈ Icc 0 (S-s), ‖realize 3 (Z t)‖ ≤ J)
    (ha : 0 ≤ a) (hb : b ≤ T) (he : b-a = δ*(S-s)) :
    Passage (clock hl hle hT R W) K M δ (height δ N (C+D*J)) (loss L (C+D*J))
      a b (inject Q (stamp δ Y (backwards S U) s) (read (Z 0)))
      (inject Q (sample U 0) (read (Z (S-s)))) := by
  have htail := (h.tail hs.1).run (hv.forward.inject hs.1 hz hD hq hj) hK hM hδ hh
    (sub_nonneg.mpr hs.2) ha hb he
  have e : stamp δ (fun t => Y (s+t)) (inserted Q s (backwards S U) Z) 0 =
      inject Q (stamp δ Y (backwards S U) s) (read (Z 0)) := by
    funext α q x
    simp only [stamp,inserted,inject,add_zero,map_add,map_smul,add_assoc]
  rw [e] at htail
  have hab := sub_nonneg.mp (he.symm ▸ mul_nonneg hδ.le (sub_nonneg.mpr hs.2))
  apply htail.append hh hδ ha hab hb hK hM h₁ (ContinuousMap.const ℝ (-δ⁻¹))
  intro α q x
  simp only [stamp,inserted,inject,sample,backwards,add_sub_cancel,sub_self,
    ContinuousMap.const_apply,neg_smul,map_add,map_smul]
  abel

end SingleControl.UniformPeriodic
