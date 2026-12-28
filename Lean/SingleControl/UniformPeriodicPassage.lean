module
public import SingleControl.UniformPeriodicRapid

/-! # Composition of rapid passages at a common scale -/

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
variable {P : Clock X (Parameters l L R T) T} {f g j : Family l L R T}

def Passage (P : Clock X (Parameters l L R T) T) (K : Set X) (M δ H B s t : ℝ)
    (f g : Family l L R T) :=
  Moves P K M s t f g (rate (H+1) δ * (t-s)) (charge δ (B+1) s t)

theorem Passage.refl (s : ℝ) (f : Family l L R T) : Passage P K M δ H B s s f f := by
  unfold Passage
  rw [sub_self,mul_zero,charge_zero]
  exact Moves.refl _ _ _ _ _

theorem Passage.jump (hK : IsCompact K) (hM : 0 < M) (hx : x ∈ space P)
    (s : ℝ) (f : Family l L R T) (A : C(ℝ,ℝ)) :
    Passage P K M δ H B s s f (fun α q y => f α q y + A α • x) := by
  unfold Passage
  rw [sub_self,mul_zero,charge_zero]
  exact Moves.jump hK hM hx s f A

theorem Passage.trans (h₁ : Passage P K M δ H B s r f g)
    (h₂ : Passage P K M δ H B r t g j)
    (hH : 0 ≤ H) (hδ : 0 < δ) (hs : 0 ≤ s) (hr : s ≤ r) (ht : r ≤ t) (he : t ≤ T) :
    Passage P K M δ H B s t f j := by
  unfold Passage at *
  rw [charge_add _ _ hs hr ht he,show rate (H+1) δ * (t-s) =
    rate (H+1) δ * (r-s) + rate (H+1) δ * (t-r) by ring]
  exact h₁.trans h₂ hr (ht.trans he)
    (mul_nonneg (rate_nonneg (by positivity) hδ) (sub_nonneg.mpr hr))
    (charge_nonneg hδ _ ht)

theorem Passage.append (h : Passage P K M δ H B s t f g)
    (hH : 0 ≤ H) (hδ : 0 < δ) (hs : 0 ≤ s) (hst : s ≤ t) (he : t ≤ T)
    (hK : IsCompact K) (hM : 0 < M) (hx : x ∈ space P)
    (A : C(ℝ,ℝ)) (eq : ∀ α q y, j α q y = g α q y + A α • x) :
    Passage P K M δ H B s t f j := by
  have e : j = fun α q y => g α q y + A α • x := funext fun α => funext fun q =>
    funext fun y => eq α q y
  rw [e]
  exact h.trans (Passage.jump hK hM hx t g A) hH hδ hs hst le_rfl he

theorem Passage.prepend (h : Passage P K M δ H B s t g j)
    (hH : 0 ≤ H) (hδ : 0 < δ) (hs : 0 ≤ s) (hst : s ≤ t) (he : t ≤ T)
    (hK : IsCompact K) (hM : 0 < M) (hx : x ∈ space P)
    (A : C(ℝ,ℝ)) (eq : ∀ α q y, g α q y = f α q y + A α • x) :
    Passage P K M δ H B s t f j := by
  have e : g = fun α q y => f α q y + A α • x := funext fun α => funext fun q =>
    funext fun y => eq α q y
  rw [e] at h
  exact (Passage.jump hK hM hx s f A).trans h hH hδ hs le_rfl hst he

end SingleControl.UniformPeriodic
