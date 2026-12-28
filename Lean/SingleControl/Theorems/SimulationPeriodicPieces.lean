module
public import SingleControl.Theorems.SimulationPeriodicCell
public import SingleControl.Theorems.SimulationPieces

/-! # Periodic comparisons on a mesh with prescribed jumps -/

@[expose] public noncomputable section
namespace SingleControl.Theorems.Simulation.Periodic
open Set MeasureTheory Auxiliary Auxiliary.Torus
open FlowAnalysis ControlFoundations ControlFoundations.Registry
open RealSmoothSobolev (SmoothField realize smooth periodic)
open PhysicalPhaseSpace (solenoidalFields projection_realize)
open PhysicalControlReachability (rhs)
open PhysicalObservations (physical physical_add physical_sub realization realization_realize)
open PhysicalEnergy (unitCell)
open TorusSobolev (projection)
open UniformPeriodic (X read read_val read_state view view_state dist_view idle idle_end Parameters)
open UniformReturn (space Window)
open Planar.Interior.SmoothReturn (Through)
open ForceProjection (project)
open scoped ContDiff
attribute [local irreducible] TorusSobolev.HasOrder
local instance : CompactSpace unitCell := isCompact_iff_compactSpace.mp isCompact_Icc

variable {u D : ℝ → SmoothField} {s t v ν T l L R W M δ : ℝ}

open UniformPeriodic (clock)
open Increments (Response Controls)
variable {a b : ℝ} {N : Finset ℝ} {ι J : Type} [Fintype ι] [TopologicalSpace J]
  {Z : ℝ → C(J,X)} {y : ℝ → X} {m r : ℝ → ℝ}
  {hl : 0 < l} {hle : l ≤ L} {hT : 0 < T} {G : ι → SmoothField}
  {P : UniformReturn.Clock X (Parameters l L R T) T}
  {q : Parameters l L R T} {f : Response J X (Parameters l L R T)}

/-- Before choosing the control, require pointwise availability on the
smooth passages. A value assigned at the cut itself is immaterial. -/
def Permitted (P : UniformReturn.Clock X (Parameters l L R T) T) (N : Finset ℝ)
    (D : ℝ → SmoothField) (M a b : ℝ) : Prop :=
  Pieces N a b fun s t => ∃ d : ℝ → SmoothField, Joint d ∧ EqOn D d (Ioo s t) ∧
    (∀ v ∈ Icc s t, d v ∈ solenoidalFields) ∧ (∀ v ∈ Icc s t, read (d v) ∈ space P) ∧
    ∀ x ∈ unitCell, ∀ v ∈ Icc s t, Through 2 (d v).val x M

/-- The physical velocity at a jump is the right limit. The incoming
velocity at the end of each smooth piece is specified before the jump.
The two scalar fields give the actual gradient and projected residual norms. -/
def Comparison (N : Finset ℝ) (D : ℝ → SmoothField) (Z : ℝ → C(J,X)) (j : J)
    (q : Parameters l L R T) (W a b : ℝ) (y : ℝ → X) (m r : ℝ → ℝ) : Prop :=
  Pieces N a b fun s t => ∃ w : ℝ → SmoothField, ∃ hw : Joint w,
    (∀ v ∈ Icc s t, w v ∈ solenoidalFields) ∧
    (∀ x ∈ unitCell, ∀ v ∈ Icc s t, Through 1 (w v).val x W) ∧
    EqOn y (fun v => read (w v)) (Ico s t) ∧ y t = read (w t) + node N Z t j ∧
    EqOn m (magnitude unitCell hw) (Ioo s t) ∧
    EqOn r (fun v => ordinaryL2Norm (residual q hw D v)) (Ioo s t)

theorem Permitted.schedule (h : Permitted P N D M a b)
    (hf : Mesh P N δ (fun v => read (D v)) Z a b f)
    (hz : ∀ z ∈ N, ∀ j, Z z j ∈ space P) : Increments.Schedule P a b f := by
  let _ : CompleteSpace X := ForcedEvolution.phase_complete 0
  apply Simulation.schedule hf _ hz
  intro s t hs hst ht hn
  obtain ⟨d,hd,he,_,ha,_⟩ := h s t hs hst ht hn
  exact ⟨fun v => read (d v),read_joint hd,fun _ hv => congrArg read (he hv),ha⟩

theorem residual_eq {d : ℝ → SmoothField} (h : EqOn D d (Ioo s t))
    (hu : Joint u) (hr : EqOn r (fun v => ordinaryL2Norm (residual q hu D v)) (Ioo s t)) :
    EqOn r (fun v => ordinaryL2Norm (residual q hu d v)) (Ioo s t) := by
  intro v hv
  simpa only [residual,h hv] using hr hv

theorem estimate (hd : Permitted (clock hl hle hT R (fun i => read (G i))) N D M a b)
    (hf : Mesh (clock hl hle hT R (fun i => read (G i))) N δ (fun v => read (D v)) Z a b f)
    (hM : 0 ≤ M) (hW : 0 ≤ W) {j : J} (hy : Comparison N D Z j q W a b y m r) (x : X) :
    Estimate (cost m (gradientRate M δ) a b) (cost r (rate L W M δ) a b)
      (period^2 * dist x (y a)) (period^2 * dist (f j q x) (y b)) := by
  have ha := hf.window
  refine follow hf j q y (integrable_pieces (N := N) ha.2.1 ?_)
    (integrable_pieces (N := N) ha.2.1 ?_) ?_ x
  · intro s t hs hst ht hn
    obtain ⟨w,hw,_,_,_,_,he,_⟩ := hy s t hs hst ht hn
    exact ⟨_,he,(gradient_continuous unitCell hw).integrableOn_Icc⟩
  · intro s t hs hst ht hn
    obtain ⟨d,hd,he,_⟩ := hd s t hs hst ht hn
    obtain ⟨w,hw,_,_,_,_,_,hr⟩ := hy s t hs hst ht hn
    have hst' : Window T s t := ⟨ha.1.trans hs,hst,ht.trans ha.2.2⟩
    exact ⟨_,residual_eq he hw hr, (residual_integrable q hw hd hst').norm.const_mul period⟩
  · intro s t hs ht hst hδ hn z
    obtain ⟨d,hd,he,hD,_,hc⟩ := hd s t hs hst.2.1 ht hn
    obtain ⟨w,hw,hw',hb,h₀,h₁,hm,hr⟩ := hy s t hs hst.2.1 ht hn
    have h' := hst.2.1.le
    have he' : EqOn (fun v => read (D v)) (fun v => read (d v)) (Ioo s t) :=
      fun _ hv => congrArg read (he hv)
    rw [integral_eq h' he',h₀ (left_mem_Ico.mpr hst.2.1),h₁,cost_eq h' hm,cost_eq h' (residual_eq he hw hr)]
    exact cell hl q hst hw hd hδ.le hM hW hw' hD hb hc z _

end SingleControl.Theorems.Simulation.Periodic
