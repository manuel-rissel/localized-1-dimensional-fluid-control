module
public import SingleControl.CalibrationChannel
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # The effective endpoint as a function of controls -/

@[expose] public noncomputable section
namespace SingleControl.Calibration
open Set Real Filter Topology MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse SingleControl.Pulse.Cartesian SingleControl.Cone.Rough
open scoped InnerProductSpace
set_option maxHeartbeats 1500000

open Planar.ArcControl

variable {A Γ E : Set Plane} {L K δ s T a b μ C H₀ : ℝ} {f : Frame L} {c : Arcs (interior A) Γ}
  {tube : Tube f A E δ} {dom : Domain (interior A) Γ} {l : VelocityInterpolation (interior A) K}
  {x : Solenoidal (interior A)} {j : Reset.Drive (interior A) T}
  {B D : Cone.Rough.V (interior A) T →L[ℝ] Load (interior A) T}
  {e : Wall L} {y z : Cone.Rough.BoundaryData c}
  {u r : Lp ℝ 2 (time T)} {Y : H (interior A)} {α β : ℝ → ℝ}
  {M N : Scalar (interior A) →L[ℝ] H (interior A)}

structure Answer (tube : Tube f A E δ) (dom : Domain (interior A) Γ) (l : VelocityInterpolation (interior A) K)
    (s : ℝ) (x : Solenoidal (interior A)) (j : Reset.Drive (interior A) T)
    (y z : Cone.Rough.BoundaryData c) (u r : Lp ℝ 2 (time T))
    (B D : Cone.Rough.V (interior A) T →L[ℝ] Load (interior A) T) (e : Wall L) where
  w : Cone.Rough.V (interior A) T
  W : ℝ → H (interior A)
  path : Path l 1 x.val w ((Cone.Rough.wallLoad dom 1 j (scaled y u) +
    (targetLoad dom (scaled z r) + errorLoad tube dom e r)) + (B+D) w) W
  final : FinalBalance l s j w W

variable (q : Answer tube dom l s x j y z u r B D e)

def Answer.endValue (q : Answer tube dom l s x j y z u r B D e) :=
  Mesh.vorticity (interior A) q.W T

private theorem sum_group {X : Type} [AddCommGroup X] {x y z a : X}
    (h : a = x+y) : x+(y+z) = a+z := by rw [h,add_assoc]

theorem force_split (dom : Domain (interior A) Γ) (j : Reset.Drive (interior A) T)
    (g d : Signals c T) (Z : Load (interior A) T) :
    Cone.Rough.wallLoad dom 1 j g + (targetLoad dom d + Z) =
      Cone.Rough.wallLoad dom 1 j (g+d) + Z :=
  sum_group (load_add (g := d) dom 1 j g)

theorem Answer.combined : Path l 1 x.val q.w
    ((Cone.Rough.wallLoad dom 1 j (scaled y u + scaled z r) +
      errorLoad tube dom e r) + (B+D) q.w) q.W :=
  Eq.mp (congrArg (fun F => Path l 1 x.val q.w (F + (B+D) q.w) q.W)
    (force_split dom j (scaled y u) (scaled z r) (errorLoad tube dom e r))) q.path

theorem answer_exists (tube : Tube f A E δ) (dom : Domain (interior A) Γ) (l : VelocityInterpolation (interior A) K)
    (x : Solenoidal (interior A)) (j : Reset.Drive (interior A) T) (y z : Cone.Rough.BoundaryData c) (e : Wall L)
    (hb : b < s) (hs : 0 < s) (hT : s < T) (h : Channel Y α u B C)
    (hw : Transported D (window a b μ M N))
    (ha : ∀ t, s ≤ t → α t = 0) (hr : ⇑r =ᵐ[time T] (Ioc a b).indicator β) :
    Nonempty (Answer tube dom l s x j y z u r B D e) := by
  have hg : ⇑(scaled z r) =ᵐ[time T] (Ioc a b).indicator (fun t => β t • z) := by
    filter_upwards [scaled_eq z r,hr] with t ht he
    rw [ht,he]
    by_cases h : t ∈ Ioc a b <;> simp [h]
  have hi : JointWall.Idle s α (scaled y u) := by
    have hsub : Icc s T ⊆ Icc 0 T := Icc_subset_Icc_left hs.le
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      ae_restrict_of_ae_restrict_of_subset hsub (scaled_eq y u),
      ae_restrict_of_ae_restrict_of_subset hsub h.value] with t ht he hv
    exact ⟨ha t ht.1,by rw [he,hv,ha t ht.1,zero_smul]⟩
  obtain ⟨J,hm,ht⟩ := h.physical
  have late := Mesh.load_late dom hs.le j hm ht (hi.mono fun _ h => h.1) (hi.mono fun _ h => h.2)
  refine (effective_path x.property h.bound hw late hb hs hT
    (target_inactive tube dom e hr hg) dom l).elim ?_
  intro w hw
  refine hw.elim ?_
  exact fun W hW => ⟨⟨w,W,hW.1,hW.2⟩⟩

end SingleControl.Calibration
