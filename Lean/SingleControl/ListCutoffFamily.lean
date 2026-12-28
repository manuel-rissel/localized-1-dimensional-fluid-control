module
public import SingleControl.ListCutoffData
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The supported family and its total integral -/
@[expose] public noncomputable section
namespace SingleControl.Joint.Trim
open Filter Set MeasureTheory Function SingleControl.Pulse
open scoped Topology ContDiff

variable {S : Finset ℝ} {T b ε : ℝ} {L : Type} [TopologicalSpace L]
    {I : Set ℝ} {A : L → ℝ → ℝ} (u : Hole S ε) (r : Refund S T b)

def lost (a : ℝ → ℝ) := a * u.u

def adjust (a : ℝ → ℝ) := a * (1 - u.u) + primitive (lost u a) T • r.f

theorem diff (a : ℝ → ℝ) :
    adjust u r a - a = primitive (lost u a) T • r.f - lost u a := by
  ext t
  simp only [adjust,lost,Pi.add_apply,Pi.sub_apply,Pi.mul_apply,Pi.one_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem prim_sub {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (x : ℝ) :
    primitive (f - g) x = primitive f x - primitive g x :=
  intervalIntegral.integral_sub (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)

theorem lost_cont {a : ℝ → ℝ} (ha : Continuous a) : Continuous (lost u a) :=
  ha.mul u.smooth.continuous

theorem adjust_cont {a : ℝ → ℝ} (ha : Continuous a) : Continuous (adjust u r a) :=
  (ha.mul (continuous_const.sub u.smooth.continuous)).add
    (continuous_const.smul r.smooth.continuous)

theorem total {a : ℝ → ℝ} (ha : Continuous a) :
    primitive (adjust u r a) T = primitive a T := by
  rw [← sub_eq_zero, ← prim_sub (adjust_cont u r ha) ha, diff,
    prim_sub (f := primitive (lost u a) T • r.f) (continuous_const.smul r.smooth.continuous) (lost_cont u ha)]
  change (∫ t in (0:ℝ)..T, primitive (lost u a) T * r.f t) - _ = 0
  rw [intervalIntegral.integral_const_mul, ← primitive, r.mass, mul_one, sub_self]

def times (I : Set ℝ) := (I ∩ tsupport (1-u.u)) ∪ tsupport r.f

theorem avoids (I : Set ℝ) : Disjoint (times u r I) (S : Set ℝ) := by
  apply Set.disjoint_left.mpr
  rintro t (⟨_,h⟩|h) ht
  · exact Set.disjoint_left.mp u.avoids h ht
  · exact (r.supp h).2 ht

theorem inside (hi : I ⊆ Ioo 0 b) : times u r I ⊆ Ioo 0 b :=
  union_subset (inter_subset_left.trans hi) (fun _ h => (r.supp h).1)

theorem support_adjust {a : ℝ → ℝ} (ha : tsupport a ⊆ I) :
    tsupport (adjust u r a) ⊆ times u r I := by
  apply (tsupport_add _ _).trans
  refine union_subset_union (subset_inter (tsupport_mul_subset_left.trans ha)
    tsupport_mul_subset_right) ?_
  exact closure_mono fun x hx h => hx (by simp [h])

theorem family (hb : b ∈ Ioo 0 T) (hA : Cone.Background T T I A) (hi : I ⊆ Ioo 0 b) :
    Cone.Background T T (times u r I) (fun i => adjust u r (A i)) := by
  have hc : IsCompact (times u r I) :=
    (hA.compact.inter_right (isClosed_tsupport _)).union r.compact
  have hu : times u r I ⊆ Ioo (T-T) T := by
    rw [sub_self]
    exact (inside u r hi).trans (Ioo_subset_Ioo_right hb.2.le)
  have hf : Clock.SmoothFamily A := ⟨fun i => (hA.valid i).smooth,hA.joint⟩
  have hd : Clock.SmoothFamily (fun i => adjust u r (A i)) :=
    (hf.mult (contDiff_const.sub u.smooth)).plus
      (Clock.scale_family ((hf.mult u.smooth).primitive_end T) r.smooth)
  have hs (i) := support_adjust u r (hA.common i)
  exact ⟨fun i => ⟨hd.1 i, hc.of_isClosed_subset (isClosed_tsupport _) (hs i), (hs i).trans hu⟩,
    hc,hu,hs,hd.2⟩

end SingleControl.Joint.Trim

