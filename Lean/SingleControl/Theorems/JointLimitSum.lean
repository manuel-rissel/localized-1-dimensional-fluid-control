module
public import SingleControl.Theorems.JointLimitAnswer

/-! # Genuine sums in the variational load and passage to zero error -/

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

def sumTrace (z : ι → Cone.Rough.BoundaryData c) (r : ι → Lp ℝ 2 (time T)) : Signals c T :=
  ∑ i, scaled (z i) (r i)

def sumErrors (tube : Tube f A E δ) (dom : Domain (interior A) Γ)
    (e : ι → Wall L) (r : ι → Lp ℝ 2 (time T)) : Load (interior A) T :=
  ∑ i, errorLoad tube dom (e i) (r i)

theorem SlotAnswer.combined (q : SlotAnswer tube dom l s x j y z u r B D e) :
    Path l 1 x.val q.w ((Cone.Rough.wallLoad dom 1 j (scaled y u + sumTrace z r) +
      sumErrors tube dom e r) + (B+D) q.w) q.W := by
  have h : listLoad tube dom z e r = targetLoad dom (sumTrace z r) + sumErrors tube dom e r := by
    let M := (wallMap (interior A) T 1).comp (wallSignal dom c T)
    have ha := map_sum M (fun i => scaled (z i) (r i)) Finset.univ
    exact (Finset.sum_add_distrib (s := Finset.univ)
      (f := fun i => targetLoad dom (scaled (z i) (r i)))
      (g := fun i => errorLoad tube dom (e i) (r i))).trans
      (congrArg (· + sumErrors tube dom e r) ha.symm)
  exact Eq.mp (congrArg (fun F => Path l 1 x.val q.w (F + (B+D) q.w) q.W)
    ((congrArg (Cone.Rough.wallLoad dom 1 j (scaled y u) + ·) h).trans
      (force_split dom j (scaled y u) (sumTrace z r) (sumErrors tube dom e r)))) q.path

variable {R : ℕ → ι → Lp ℝ 2 (time T)} {e' : ℕ → ι → Wall L}

theorem sumTrace_limit (z : ι → Cone.Rough.BoundaryData c)
    (hr : ∀ i, Tendsto (fun n => R n i) atTop (𝓝 (r i))) :
    Tendsto (fun n => sumTrace z (R n)) atTop (𝓝 (sumTrace z r)) :=
  tendsto_finsetSum _ fun i _ => scaled_limit (z i) (hr i)

theorem sumErrors_limit (tube : Tube f A E δ) (dom : Domain (interior A) Γ) (e : ι → Wall L)
    (hr : ∀ i, Tendsto (fun n => R n i) atTop (𝓝 (r i))) :
    Tendsto (fun n => sumErrors tube dom e (R n)) atTop (𝓝 (sumErrors tube dom e r)) :=
  tendsto_finsetSum _ fun i _ =>
    scaled_limit ((wallLoad tube dom (e i)).comp (curl (interior A))) (hr i)

private theorem normBound {E : Type} [NormedAddCommGroup E] {u : ℕ → E} {w : E}
    (h : Tendsto u atTop (𝓝 w)) : ∃ C : ℝ, ∀ n, ‖u n‖ ≤ C := by
  obtain ⟨C,ha⟩ := (Metric.isBounded_range_of_tendsto u h).exists_norm_le
  exact ⟨C,fun n => ha _ (mem_range_self n)⟩

private theorem finite_zero {E : Type} [NormedAddCommGroup E] {v : ℕ → ι → E}
    (h : ∀ i, Tendsto (fun n => v n i) atTop (𝓝 0)) :
    Tendsto (fun n => ∑ i, v n i) atTop (𝓝 0) := by
  simpa only [Finset.sum_const_zero] using (tendsto_finsetSum Finset.univ fun i _ => h i)

theorem sumErrors_zero (tube : Tube f A E δ) (dom : Domain (interior A) Γ)
    (he : ∀ i, Tendsto (fun n => e' n i) atTop (𝓝 0))
    (hr : ∀ i, Tendsto (fun n => R n i) atTop (𝓝 (r i))) :
    Tendsto (fun n => sumErrors tube dom (e' n) (R n)) atTop (𝓝 0) :=
  finite_zero (v := fun n i => errorLoad tube dom (e' n i) (R n i))
    fun i => errors_zero (r := fun n => R n i) tube dom (he i) (normBound (hr i)).choose_spec

end SingleControl.Calibration
