module
public import SingleControl.Theorems.SimulationWallPieces

/-! # Smooth controls simulating a piecewise smooth bounded auxiliary force -/

@[expose] public noncomputable section
namespace SingleControl.Theorems.Simulation.Bounded
open Set Filter MeasureTheory Auxiliary LocalizedBoundary LocalizedBoundary.Spatial
open FlowAnalysis.GlobalVectorCalculus (planarCurl planarCurl_contDiff)
open FlowAnalysis.PhysicalStress (transport)
open FlowAnalysis.ViscousProfiles (negativeLaplacian negativeLaplacian_contDiff)
open FlowAnalysis.GlobalBackgroundEvolution (timeDerivative hasDerivAt_timeDerivative)
open Planar.WallData (read read_ae joint_read region)
open Planar.Linearised.Wall (project)
open Planar.Interior.SmoothReturn (Through)
open Energy (gradientOperator)
open UniformReturn (space Window)
open scoped Topology InnerProductSpace ContDiff

variable {Ω Γ : Set Plane} {dom : Domain Ω Γ} {w z : Plane → Plane}
  {u D : ℝ → Plane → Plane} {s t ν T l L R W M δ : ℝ}

open Auxiliary.Wall (field projected load)
open UniformReturn.Bounded (idle idle_end Parameters clock translations End)
open Planar.Interior.Multiple (drive)
open Planar.Interior.Passage (shift_force)

open Increments (Response Controls)
variable {a b : ℝ} {N : Finset ℝ} {ι J : Type} [Fintype ι] [TopologicalSpace J]
  {Z : ℝ → C(J,Solenoidal Ω)} {y d : ℝ → Solenoidal Ω} {m r : ℝ → ℝ}
  {hl : 0 < l} {G : ι → X Ω}
  {q : Parameters Ω l L R T} {f : Response J (Solenoidal Ω) (Parameters Ω l L R T)}

variable [CompactSpace J] {B : Set (Solenoidal Ω)} {ε : ℝ}

theorem permitted_smooth (hd : Smooth D) (N : Finset ℝ)
    (hs : ∀ v ∈ Icc a b, Lions dom (slice hd v))
    (ha : ∀ v ∈ Icc a b, field dom hd v ∈ translations dom G hl L R T) :
    ∃ M : ℝ, 0 ≤ M ∧ Permitted dom G hl L R T N (field dom hd) M a b := by
  obtain ⟨M,hM,h⟩ := Auxiliary.uniform hd dom.bounded.isCompact_closure a b 2
  refine ⟨M,zero_le_one.trans hM,?_⟩
  intro s t hs' _ ht _
  have hi := Icc_subset_Icc hs' ht
  exact ⟨D,hd,fun _ _ => rfl,fun v hv => hs v (hi hv),fun v hv => ha v (hi hv),
    fun x hx v hv => h x hx v (hi hv)⟩

/-- At each old jump both velocities receive the prescribed increment.
The smooth controls are chosen before the viscosity, the ambient force,
the initial state and the comparison path. -/
theorem simulate (dom : Domain Ω Γ) (G : ι → X Ω) (hl : 0 < l)
    (hd : Permitted dom G hl L R T N d M a b)
    (hw : Window T a b) (hM : 0 ≤ M) (hW : 0 ≤ W) (hB : IsCompact B)
    (Z₀ : C(J,Solenoidal Ω)) (Z : ℝ → C(J,Solenoidal Ω))
    (hz₀ : ∀ j, Z₀ j ∈ translations dom G hl L R T)
    (hz : ∀ v ∈ N, ∀ j, Z v j ∈ translations dom G hl L R T)
    (he : 0 < ε) :
    ∃ α : J → ι → ℝ → ℝ, Controls a b α ∧ ∀ j, ∀ q : Parameters Ω l L R T,
      ∀ x ∈ B, ∃ z, End q.ν a b (drive q.F G (α j)) x z ∧
        ∀ y m r, Comparison dom N d Z j q W a b y m r →
          dist z (y b) < ε + Real.exp ((∫ v in a..b, m v) + ε) *
            (dist (x + Z₀ j) (y a) + ((∫ v in a..b, r v) + ε)) := by
  obtain ⟨δ,hδ,hr,hg⟩ := fine_enough ‖load dom‖ L W M a b he
  obtain ⟨f,hf⟩ := exists_mesh (clock dom G hl L R T) N d Z hw hδ
  obtain ⟨α,hα,h⟩ := Increments.bounded_schedule dom G hl hB Z₀ hz₀
    (hd.schedule hf hz) he
  refine ⟨α,hα,fun j q x hx => ?_⟩
  obtain ⟨z,hz,hclose⟩ := h j q x hx
  refine ⟨z,hz,fun y m r hy => ?_⟩
  have hbound := finish (estimate hd hf hM hW hy (x + Z₀ j)) dist_nonneg hg hr
  exact (dist_triangle _ _ _).trans_lt (add_lt_add_of_lt_of_le hclose hbound)

end SingleControl.Theorems.Simulation.Bounded
