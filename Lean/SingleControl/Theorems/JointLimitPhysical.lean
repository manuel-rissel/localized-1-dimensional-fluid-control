module
public import SingleControl.Theorems.JointLimitSum
public import SingleControl.Theorems.CalibrationSolution

/-! # Physical interpretation of the finite list's limiting path -/

@[expose] public noncomputable section
namespace SingleControl.Calibration
open Set Real Filter Topology MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse SingleControl.Pulse.Cartesian SingleControl.Cone.Rough
open scoped InnerProductSpace


open Planar.ArcControl

variable {A Γ E : Set Plane} {L K δ s T a b μ C H₀ : ℝ} {f : Frame L} {c : Arcs (interior A) Γ}
  {tube : Tube f A E δ} {dom : Domain (interior A) Γ} {l : VelocityInterpolation (interior A) K}
  {x : Solenoidal (interior A)} {j : Reset.Drive (interior A) T}
  {B D : Cone.Rough.V (interior A) T →L[ℝ] Load (interior A) T}
  {y : Cone.Rough.BoundaryData c}
  {u : Lp ℝ 2 (time T)} {Y : H (interior A)} {α : ℝ → ℝ}
  {M N : Scalar (interior A) →L[ℝ] H (interior A)}

variable {ι : Type} [Fintype ι] {z : ι → Cone.Rough.BoundaryData c} {e : ι → Wall L}
  {r : ι → Lp ℝ 2 (time T)} {β : ι → ℝ → ℝ}

def listTrace (tube : Tube f A E δ) (dom : Domain (interior A) Γ)
    (g : Signals c T) (e : ι → Wall L) (r : ι → Lp ℝ 2 (time T)) :
    Lp (H1 (interior A)) 2 (time T) :=
  wallSignal dom c T g + ∑ i, scaled (fullInsertion tube dom (e i)) (r i)

private theorem trace_add {w v : Lp (H1 (interior A)) 2 (time T)}
    (h : TraceInput (interior A) T w) (g : TraceInput (interior A) T v) :
    TraceInput (interior A) T (w + v) := by
  filter_upwards [h,g,Lp.coeFn_add w v] with t ht hv hh
  rw [hh,Pi.add_apply,map_add]
  exact (Cone.Rough.Wall (interior A)).add_mem ht hv

private theorem trace_sum {w : ι → Lp (H1 (interior A)) 2 (time T)}
    {v : Lp (H1 (interior A)) 2 (time T)}
    (hv : TraceInput (interior A) T v)
    (h : ∀ i, TraceInput (interior A) T (w i)) :
    TraceInput (interior A) T (v + ∑ i, w i) := by
  classical
  suffices aux : ∀ s : Finset ι, TraceInput (interior A) T (v + ∑ i ∈ s, w i) from aux _
  intro u
  induction u using Finset.induction_on with
  | empty => rw [Finset.sum_empty,add_zero]; exact hv
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,add_comm (w i),← add_assoc]
    exact trace_add ih (h i)

theorem listTrace_input (tube : Tube f A E δ) (dom : Domain (interior A) Γ)
    (g : Signals c T) (e : ι → Wall L) (r : ι → Lp ℝ 2 (time T)) :
    TraceInput (interior A) T (listTrace tube dom g e r) := by
  exact trace_sum (wallSignal_trace dom g)
    fun i => fullInsertion_signal tube dom (e i) (r i)

private theorem add_list_load {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (F : Y) (A : X →L[ℝ] Y)
    (u : X) (v : ι → X) {e : ι → Y} (h : ∀ i, A (v i) = e i) :
    F + A (u + ∑ i, v i) = F + A u + ∑ i, e i := by
  rw [map_add,map_sum,add_assoc]
  simp only [h]

theorem listTrace_force (tube : Tube f A E δ) (dom : Domain (interior A) Γ)
    (j : Reset.Drive (interior A) T) (g : Signals c T)
    (e : ι → Wall L) (r : ι → Lp ℝ 2 (time T)) :
    source (wallMap (interior A) T 1) j (listTrace tube dom g e r) =
      Cone.Rough.wallLoad dom 1 j g + sumErrors tube dom e r := by
  exact add_list_load (body (interior A) T j) (wallMap (interior A) T 1)
    (wallSignal dom c T g) (fun i => scaled (fullInsertion tube dom (e i)) (r i))
    (fun i => fullInsertion_map tube dom (e i) (r i))

variable {η : ℝ} {X₀ : H (interior A)}

theorem SlotAnswer.physical (q : SlotAnswer tube dom l s x j y z u r B D e)
    (h : Channel Y α u B C) (hw : Transported D (window a b μ M N))
    (hM : ∀ v : Scalar (interior A), ∀ᵐ t ∂volume.restrict (interior A),
      M v t = v t • (η • X₀ t))
    (hN : ∀ v : Scalar (interior A), ∀ᵐ t ∂volume.restrict (interior A),
      N v t = v t • Y t) :
    Cone.Rough.Solution l 1 x.val (packetDrift a b η μ α Y X₀) j
      (listTrace tube dom (scaled y u + sumTrace z r) e r) q.w q.W := by
  obtain ⟨J,hJ,hB⟩ := h.physical
  have hW := multiply_window (T := T) (a := a) (b := b) (μ := μ) hM hN
  refine ⟨listTrace_input tube dom _ _ _,J + window a b μ M N,B+D,
    multiply_sum hJ hW,transport_sum hB hw,?_⟩
  exact Eq.mp (congrArg (fun F => Path l 1 x.val q.w (F + (B+D) q.w) q.W)
    (listTrace_force tube dom j (scaled y u + sumTrace z r) e r).symm) q.combined

end SingleControl.Calibration
