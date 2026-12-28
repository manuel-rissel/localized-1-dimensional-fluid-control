module
public import SingleControl.UniformPeriodicReversal

/-! # Return stability in the prescribed Fourier topologies -/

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
open Energy.Torus (Graph Stable Path Admissible)
open PhysicalSobolevLowering (lowerNat lowerNat_realize)
variable {m : ℕ} {k : Energy.Forcing} {v w₁ : Sobolev (m : ℝ)}

def forget (m : ℕ) : Sobolev (m:ℝ) →L[ℝ] U0 :=
  (lowerNat 0 m (Nat.zero_le m)).restrictScalars ℝ

theorem forget_realize (m : ℕ) (w : SmoothField) : forget m (realize m w) = realize 0 w :=
  lowerNat_realize 0 m (Nat.zero_le m) w

def ambient (P : Clock X (Parameters l L R T) T) (m : ℕ) : Submodule ℝ (Sobolev (m:ℝ)) :=
  ((space P).map (phase 0).subtype).comap (forget m).toLinearMap

theorem mem_ambient : v ∈ ambient P m ↔ ∃ x ∈ space P, x.val = forget m v := Iff.rfl

theorem ambient_state (hw : w ∈ solenoidalFields) :
    realize m w ∈ ambient P m ↔ read w ∈ space P := by
  rw [mem_ambient,forget_realize,read_state hw]
  constructor
  · rintro ⟨x,hx,he⟩
    exact (show x = state w hw from Subtype.ext he) ▸ hx
  exact fun h => ⟨_,h,rfl⟩

theorem ambient_closed (P : Clock X (Parameters l L R T) T) (m : ℕ) :
    IsClosed (ambient P m : Set (Sobolev (m:ℝ))) := by
  have h : IsClosed (phase 0 : Set U0) := (smoothStates 0).isClosed_topologicalClosure
  exact (h.isClosedMap_subtype_val _ (closed_space P)).preimage (forget m).continuous

theorem forget_dist (v w : Sobolev (m:ℝ)) : dist (forget m v) (forget m w) ≤ dist v w := by
  rw [dist_eq_norm,dist_eq_norm,← map_sub]
  exact PhysicalSobolevLowering.lowerNat_norm_le _ _ (Nat.zero_le _) _

theorem graph_forget (hg : (v,w₁) ∈ Graph m Y s S) :
    (forget m v,forget m w₁) ∈ Graph 0 Y s S := by
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨_,⟨Z,hz,h₀,h₁,rfl⟩,hd⟩ := Metric.mem_closure_iff.mp hg ε hε
  refine ⟨_,⟨Z,hz,h₀,h₁,rfl⟩,?_⟩
  rw [Prod.dist_eq] at hd ⊢
  change max (dist (forget m v) (realize 0 (Z s))) (dist (forget m w₁) (realize 0 (Z S))) < ε
  rw [← forget_realize m,← forget_realize m]
  exact (max_le_max (forget_dist _ _) (forget_dist _ _)).trans_lt hd

theorem graph_end (hg : (v,w₁) ∈ Graph m Y s S) (hs : s ≤ S) :
    forget m w₁ ∈ phase 0 := by
  apply (show Graph 0 Y s S ⊆ Prod.snd ⁻¹' (phase 0 : Set U0) from ?_) (graph_forget hg)
  apply closure_minimal _ ((smoothStates 0).isClosed_topologicalClosure.preimage continuous_snd)
  rintro _ ⟨Z,hz,_,_,rfl⟩
  exact (state _ (hz.sol _ (right_mem_Icc.mpr hs))).property

theorem stable (hl : 0 < l) (hle : l ≤ L) (hT : 0 < T) (R : ℝ) (W : ι → X)
    (m : ℕ) (k : Energy.Forcing) :
    Stable m k (ambient (clock hl hle hT R W) m) := by
  intro S hS Y F h h₀ h₁ hf s hs u v hg hu
  obtain ⟨x,hx,ex⟩ := mem_ambient.mp hu
  let y : X := ⟨_,graph_end hg hs.2⟩
  have he : (x.val,y.val) ∈ Graph 0 Y s S := by rw [ex]; exact graph_forget hg
  have hy := Energy.Torus.driven h
  refine mem_ambient.mpr ⟨y,reversal hy hS hs ?_ ?_ ?_ he hx,rfl⟩
  · exact (ambient_state (hy.sol _ (left_mem_Icc.mpr hS.le))).mp h₀
  · exact (ambient_state (hy.sol _ (right_mem_Icc.mpr hS.le))).mp h₁
  intro t ht
  exact (ambient_state (h.force _ ht).1).mp (hf t ht)

end SingleControl.UniformPeriodic
