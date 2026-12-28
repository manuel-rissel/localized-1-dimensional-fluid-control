module
public import SingleControl.AppendixWallTrain

/-! # One common schedule and uniform primitive control -/

@[expose] public noncomputable section
namespace SingleControl.AppendixWall
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff Topology InnerProductSpace

open SingleControl.Pulse SingleControl.Pulse.Cartesian
open SingleControl.Cone.Rough SingleControl.Pulse.Cartesian.SlotEnergy
open Planar.FreeControl (Trace)

variable {P : Type} [TopologicalSpace P] {m n : ℕ} {x y r ε : ℝ} {hr : 0 < r}

def Schedule (B : Program P m) (x y r : ℝ) (hr : 0 < r) (n : ℕ) (ε : ℝ) : Prop :=
  (∀ k, Continuous (fun z : P × ℝ => iteratedDeriv k (B.signals n x r hr z.1) z.2)) ∧
  (∀ (i : Fin n × Fin m) k, Continuous (fun z : P × ℝ =>
    iteratedDeriv k ((B.data z.1).slots x r hr i).signal z.2)) ∧
  ∀ p : P, let s := (B.data p).slots (n := n) x r hr
  Packed y (y-x) s ∧ tsupport (train s) ⊆ Icc x y ∧
  (∀ i, primitive (s i).signal y = 0) ∧ primitive (train s) y = 0 ∧
  ∀ t, |primitive (train s) t| < ε

theorem schedule (B : Program P m) (hx : 0 ≤ x) (hε : 0 < ε) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ (hr : 0 < r) (n : ℕ), x + n*r = y → Schedule B x y r hr n ε := by
  have h₂ : 0 < 1 / (2 * ((m:ℝ)+1)) := by positivity
  have lim (C : ℝ) : Tendsto (fun r : ℝ => r*C) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_id (x := 𝓝 (0:ℝ))).mul_const C).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
  filter_upwards [(lim ((B.base.G+1)^2)).eventually (gt_mem_nhds h₂),Ioo_mem_nhdsGT zero_lt_one,
    (lim B.base.coefficient).eventually (gt_mem_nhds hε)] with r h₃ h₄ h₅
  intro hr n hn
  refine ⟨B.signals_continuous n x hr,B.slot_continuous x hr,fun p => ?_⟩
  have hf : (B.data p).Fine r := ⟨h₄.2.le,h₃.le⟩
  have hp := (B.data p).packed (Δ := y-x) hr hf hx (by linarith) hn.le
  have hs := hp.control.support
  rw [sub_sub_cancel] at hs
  exact ⟨hp,hs.trans Ioo_subset_Icc_self,fun i => Slot.primitive_zero _ (hp.afterZero i)
    (fun h => (lt_irrefl y) (hp.inside i h).2),hp.zero,fun t =>
      (hp.bound (mul_nonneg hr.le (B.data p).coeff_nonneg)
        ((B.data p).slot_bound x hr hf.1) t).trans_lt h₅⟩

theorem fine_counts (hxy : x < y) (p : ℝ → Prop) (h : ∀ᶠ r : ℝ in 𝓝[>] 0, p r) :
    ∀ᶠ n : ℕ in atTop, 0 < (y-x)/n ∧ x + n*((y-x)/n) = y ∧ p ((y-x)/n) := by
  have ht : Tendsto (fun n : ℕ => (y-x)/(n:ℝ)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨(tendsto_natCast_atTop_atTop.const_div_atTop _), ((eventually_gt_atTop 0).mono
        fun _ hn => div_pos (sub_pos.mpr hxy) (Nat.cast_pos.mpr hn))⟩
  filter_upwards [eventually_gt_atTop 0,ht.eventually h] with n hn he
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  exact ⟨div_pos (sub_pos.mpr hxy) hp,by rw [mul_div_cancel₀ _ hp.ne', add_sub_cancel],he⟩

end SingleControl.AppendixWall
