module
public import SingleControl.Theorems.SimulationWallCell
public import SingleControl.Theorems.SimulationPieces

/-! # Bounded comparisons on a mesh with prescribed jumps -/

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

/-- A piecewise smooth auxiliary force with pointwise availability.
Only a spatial bound is required on each smooth piece. -/
def Permitted (dom : Domain Ω Γ) (G : ι → X Ω) (hl : 0 < l) (L R T : ℝ)
    (N : Finset ℝ) (d : ℝ → Solenoidal Ω) (M a b : ℝ) : Prop :=
  Pieces N a b fun s t => ∃ D : ℝ → Plane → Plane, ∃ hd : Smooth D,
    EqOn d (field dom hd) (Ioo s t) ∧
    (∀ v ∈ Icc s t, Lions dom (slice hd v)) ∧
    (∀ v ∈ Icc s t, field dom hd v ∈ translations dom G hl L R T) ∧
    ∀ x ∈ closure Ω, ∀ v ∈ Icc s t, Through 2 (D v) x M

/-- The velocity y is read on the right at every cut. The scalar fields m
and r are the spatial gradient norm and the projected residual norm. -/
def Comparison (dom : Domain Ω Γ) (N : Finset ℝ) (d : ℝ → Solenoidal Ω)
    (Z : ℝ → C(J,Solenoidal Ω)) (j : J) (q : Parameters Ω l L R T) (W a b : ℝ)
    (y : ℝ → Solenoidal Ω) (m r : ℝ → ℝ) : Prop :=
  Pieces N a b fun s t => ∃ u : ℝ → Plane → Plane, ∃ hu : Smooth u,
    (∀ v ∈ Icc s t, Lions dom (slice hu v)) ∧
    (∀ x ∈ closure Ω, ∀ v ∈ Icc s t, Through 1 (u v) x W) ∧
    EqOn y (field dom hu) (Ico s t) ∧ y t = field dom hu t + node N Z t j ∧
    EqOn m (magnitude (region dom) hu) (Ioo s t) ∧
    EqOn r (fun v => ‖residual dom q hu d v‖) (Ioo s t)

theorem Permitted.schedule (h : Permitted dom G hl L R T N d M a b)
    (hf : Mesh (clock dom G hl L R T) N δ d Z a b f)
    (hz : ∀ z ∈ N, ∀ j, Z z j ∈ translations dom G hl L R T) :
    Increments.Schedule (clock dom G hl L R T) a b f := by
  apply Simulation.schedule hf _ hz
  intro s t hs hst ht hn
  obtain ⟨D,hd,he,_,ha,_⟩ := h s t hs hst ht hn
  exact ⟨_,Wall.field_continuous dom hd,he,ha⟩

theorem residual_eq {d' : ℝ → Solenoidal Ω} (h : EqOn d d' (Ioo s t))
    (hu : Smooth u) (hr : EqOn r (fun v => ‖residual dom q hu d v‖) (Ioo s t)) :
    EqOn r (fun v => ‖residual dom q hu d' v‖) (Ioo s t) := by
  intro v hv
  simpa only [residual,h hv] using hr hv

theorem estimate (hd : Permitted dom G hl L R T N d M a b)
    (hf : Mesh (clock dom G hl L R T) N δ d Z a b f)
    (hM : 0 ≤ M) (hW : 0 ≤ W) {j : J} (hy : Comparison dom N d Z j q W a b y m r)
    (x : Solenoidal Ω) :
    Estimate (cost m (gradientRate M δ) a b) (cost r (rate dom L W M δ) a b)
      (dist x (y a)) (dist (f j q x) (y b)) := by
  have ha := hf.window
  rw [← one_mul (dist x _),← one_mul (dist (f j q x) _)]
  refine follow hf j q y (integrable_pieces (N := N) ha.2.1 ?_)
    (integrable_pieces (N := N) ha.2.1 ?_) ?_ x
  · intro s t hs hst ht hn
    obtain ⟨u,hu,_,_,_,_,he,_⟩ := hy s t hs hst ht hn
    exact ⟨_,he,(gradient_continuous (region dom) hu).integrableOn_Icc⟩
  · intro s t hs hst ht hn
    obtain ⟨D,hD,he,_⟩ := hd s t hs hst ht hn
    obtain ⟨u,hu,_,_,_,_,_,hr⟩ := hy s t hs hst ht hn
    have hst' : Window T s t := ⟨ha.1.trans hs,hst,ht.trans ha.2.2⟩
    exact ⟨_,residual_eq he hu hr,(residual_integrable dom q hu hD hst').norm⟩
  · intro s t hs ht hst hδ hn z
    obtain ⟨D,hd,he,hD,_,hc⟩ := hd s t hs hst.2.1 ht hn
    obtain ⟨u,hu,hw,hb,h₀,h₁,hm,hr⟩ := hy s t hs hst.2.1 ht hn
    have h' := hst.2.1.le
    rw [one_mul,one_mul,integral_eq h' he,h₀ (left_mem_Ico.mpr hst.2.1),h₁,
      cost_eq h' hm,cost_eq h' (residual_eq he hu hr)]
    exact cell dom hl q hst hu hd hδ.le hM hW hw hD hb hc z _

end SingleControl.Theorems.Simulation.Bounded
