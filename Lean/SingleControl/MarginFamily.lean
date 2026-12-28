module
public import SingleControl.MarginNegative
public import SingleControl.MarginPositive
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Compact families of strong solutions on a given time slot -/
@[expose] public noncomputable section
namespace SingleControl.Reversal
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open Planar.ArcControl SingleControl.Reset SingleControl.JointWall
open SingleControl.Cone.Rough SingleControl.Wall
open scoped Topology ContDiff
set_option maxHeartbeats 650000

variable {Ω Γ : Set Plane} {dom : Domain Ω Γ} {c : Arcs Ω Γ} {p : Densities c}
  {Y : H Ω} {φ α β : ℝ → ℝ} {T a b d e σ w η ε : ℝ} {G J : RunLeg Ω}
  {K : Type} [TopologicalSpace K] [CompactSpace K]
  {X Z : C(K,Scalar Ω)} {F : C(K,Drive Ω T)}

variable {D : Chart Ω (frontier Ω)} {f : C(K,Drive Ω d)}

variable [pa : GatePair] {m : HarmonicLifts D} (j : TraceLifts m)
  {A B : Margin d → ℝ → ℝ}

theorem family_evolution (hd : 0 < d) (X : C(K,Scalar Ω))
    (hf : ∀ k, ⇑(f k) =ᵐ[time d] fun t => F k (a+t))
    (ha : regularSignal A) (hb : regularSignal B) :
    ∃ Z : C(Margin d × K,Scalar Ω), ∀ r k,
      ∃ s : ScalarSegment j 1 a (a+d) (F k)
        (reconstruction m.mean.dom.curl_bijective (X k)) (A r) (B r),
        s.graphBound ∧ Z (r,k) = s.z (a+d) := by
  obtain ⟨V,hV⟩ := joint_evolution j zero_lt_one hd
    (fun i : Margin d × K => reconstruction m.mean.dom.curl_bijective (X i.2))
    (by simp only [curl_reconstruction]; exact X.continuous.comp continuous_snd)
    (fun i => F i.2) ⟨fun i => f i.2,f.continuous.comp continuous_snd⟩
    (fun i => hf i.2) (fun i => A i.1) (fun i => B i.1)
    (fun i => ha.1 i.1) (fun i => hb.1 i.1)
    (ha.2.1.comp (continuous_fst.fst.prodMk continuous_snd))
    (ha.2.2.comp (continuous_fst.fst.prodMk continuous_snd))
    (hb.2.1.comp (continuous_fst.fst.prodMk continuous_snd))
    (hb.2.2.comp (continuous_fst.fst.prodMk continuous_snd))
  exact ⟨V,fun r k => hV (r,k)⟩

omit pa [CompactSpace K] in
theorem force_interval (ha : 0 ≤ a) (ht : a+d ≤ T) (F : Drive Ω T) :
    MemLp (⇑F) 2 (volume.restrict (Icc a (a+d))) :=
  (Lp.memLp F).mono_measure (Measure.restrict_mono_set _ (Icc_subset_Icc ha ht))

omit pa [CompactSpace K] in
theorem support_interval (h : Control d d α) (a : ℝ) :
    tsupport (JointWall.delay a α) ⊆ Icc a (a+d) := by
  have hs := h.support
  rw [sub_self] at hs
  apply (delayed_support hs a).trans
  rintro _ ⟨t,ht,rfl⟩
  exact ⟨le_add_of_nonneg_right ht.1.le,add_le_add_right ht.2.le _⟩

end SingleControl.Reversal
