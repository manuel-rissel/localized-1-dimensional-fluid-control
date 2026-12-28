module
public import SingleControl.Theorems.JointLimitSum

/-! # Identifying the simultaneous boundary datum with its Bochner class -/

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

theorem sumTrace_ae (z : ι → Cone.Rough.BoundaryData c)
    (hr : ∀ i, ⇑(r i) =ᵐ[time T] β i) :
    ∀ᵐ t ∂time T, sumTrace z r t = ∑ i, β i t • z i := by
  have hh : ∀ᵐ t ∂time T, ∀ i, scaled (z i) (r i) t = β i t • z i := by
    refine ae_all_iff.mpr fun i => ?_
    filter_upwards [scaled_eq (z i) (r i),hr i] with t h he
    rw [h,he]
  unfold sumTrace
  filter_upwards [hh,Lp.coeFn_finsetSum Finset.univ (fun i => scaled (z i) (r i))]
    with t h he
  rw [he,Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => h i

theorem sumTrace_signal {g : Signals c T}
    (hg : ∀ᵐ t ∂time T, g t = α t • y + ∑ i, β i t • z i)
    (hu : ⇑u =ᵐ[time T] α) (hr : ∀ i, ⇑(r i) =ᵐ[time T] β i) :
    g = scaled y u + sumTrace z r := by
  apply Lp.ext
  filter_upwards [hg,hu,scaled_eq y u,sumTrace_ae z hr,
    Lp.coeFn_add (scaled y u) (sumTrace z r)] with t h ht hh he h'
  rw [h',Pi.add_apply,hh,ht,he,h]

end SingleControl.Calibration
