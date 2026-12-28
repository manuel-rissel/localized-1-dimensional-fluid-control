module
public import SingleControl.Theorems.JointLimitLoad
public import SingleControl.Theorems.JointLimitMeasured

/-! # The nonlinear limiting answer is constructed by the analytic solver -/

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

structure SlotAnswer (tube : Tube f A E δ) (dom : Domain (interior A) Γ) (l : VelocityInterpolation (interior A) K)
    (s : ℝ) (x : Solenoidal (interior A)) (j : Reset.Drive (interior A) T)
    (y : Cone.Rough.BoundaryData c) (z : ι → Cone.Rough.BoundaryData c)
    (u : Lp ℝ 2 (time T)) (r : ι → Lp ℝ 2 (time T))
    (B D : Cone.Rough.V (interior A) T →L[ℝ] Load (interior A) T) (e : ι → Wall L) where
  w : Cone.Rough.V (interior A) T
  W : ℝ → H (interior A)
  path : Path l 1 x.val w ((Cone.Rough.wallLoad dom 1 j (scaled y u) +
    listLoad tube dom z e r) + (B+D) w) W
  final : FinalBalance l s j w W


def SlotAnswer.endValue (q : SlotAnswer tube dom l s x j y z u r B D e) :=
  Mesh.vorticity (interior A) q.W T

theorem slot_answer_exists (tube : Tube f A E δ) (dom : Domain (interior A) Γ) (l : VelocityInterpolation (interior A) K)
    (x : Solenoidal (interior A)) (j : Reset.Drive (interior A) T) (y : Cone.Rough.BoundaryData c)
    (z : ι → Cone.Rough.BoundaryData c) (e : ι → Wall L)
    (hb : b < s) (hs : 0 < s) (hT : s < T) (h : Channel Y α u B C)
    (hw : Transported D (window a b μ M N))
    (ha : ∀ t, s ≤ t → α t = 0) (hr : ∀ i, ⇑(r i) =ᵐ[time T] (Ioc a b).indicator (β i)) :
    Nonempty (SlotAnswer tube dom l s x j y z u r B D e) := by
  have hi : JointWall.Idle s α (scaled y u) := by
    have hsub : Icc s T ⊆ Icc 0 T := Icc_subset_Icc_left hs.le
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      ae_restrict_of_ae_restrict_of_subset hsub (scaled_eq y u),
      ae_restrict_of_ae_restrict_of_subset hsub h.value] with t ht he hv
    exact ⟨ha t ht.1,by rw [he,hv,ha t ht.1,zero_smul]⟩
  obtain ⟨J,hm,ht⟩ := h.physical
  have late := Mesh.load_late dom hs.le j hm ht (hi.mono fun _ h => h.1) (hi.mono fun _ h => h.2)
  refine (effective_path x.property h.bound hw late hb hs hT
    (listLoad_inactive tube dom z e hr) dom l).elim ?_
  intro w hw
  refine hw.elim ?_
  exact fun W hW => ⟨⟨w,W,hW.1,hW.2⟩⟩

end SingleControl.Calibration
