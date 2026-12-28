module

public import SingleControl.Theorems.Outflow
public import SingleControl.AppendixWallTime

/-! # Keeping the prescribed inflow and cancelling all outflow vorticity -/

@[expose] public noncomputable section
namespace SingleControl.Theorems
open SingleControl.AppendixWall
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff Topology
open SingleControl.Pulse SingleControl.Pulse.Cartesian SingleControl.Cone.Rough

variable {A Γ E : Set Plane} {T L δ R : ℝ} {S : Type} [TopologicalSpace S]
  {f : Frame L} {P : Type} [TopologicalSpace P] {φ Q Ht : ℝ → ℝ}
  {π : S → P} {J : Set ℝ}

theorem outflow_cancellation [CompactSpace S] [T2Space S] [CompactSpace P] [T2Space P]
    (band : CollarWave.Band f (interior A) E δ R) (tube : Tube f A E δ)
    (dom : Domain (interior A) Γ)
    (hq : ContDiff ℝ ∞ Q) (hp : Function.Periodic Q L)
    (h₀ : (∫ t in (0:ℝ)..L, Q t) = 0)
    (hφ : ContDiff ℝ ∞ φ) (hper : Function.Periodic φ L)
    (hin : ∀ x, φ x ≠ 0 → Q x = -Ht x ∧ 0 < Ht x)
    {b : P → ℝ → ℝ} (hπ : Continuous π)
    {w : S → Scalar (interior A)} {F : S → Lp (H (interior A)) 2 (time T)}
    (hb : Cone.Background T T J b) (hw : Continuous w) (hf : Continuous F) (hT : 0 < T) :
    ∃ D : P → Correction L T, Continuous D ∧
      (∀ p, ∀ᵐ t ∂time T, ∀ᵐ x ∂volume.restrict (Ico (0:ℝ) L),
        b p t * φ x + D p t x = max (b p t) 0 * φ x) ∧
      Realized tube dom Q φ (b ∘ π) π J D w F := by
  have hm : MemLp φ 2 (volume.restrict (Ico (0:ℝ) L)) :=
    hφ.continuous.continuousOn.memLp_of_subset_isCompact isCompact_Icc
      measurableSet_Ico Ico_subset_Icc_self
  let Φ : Calibration.Wall L := hm.toLp _
  have hc : Continuous (fun z : P × ℝ => b z.1 z.2) := by
    simpa only [iteratedDeriv_zero] using hb.joint 0
  let d (p : P) (t : ℝ) := max (-(b p t)) 0 • Φ
  obtain ⟨D,hd,he⟩ := time_sample T (g := d)
    ((hc.neg.max continuous_const).smul continuous_const)
  have hval (p : P) : ∀ᵐ t ∂time T, ∀ᵐ x ∂volume.restrict (Ico (0:ℝ) L),
      D p t x = φ x * max (-(b p t)) 0 := by
    filter_upwards [he p] with t ht
    rw [ht]
    filter_upwards [hm.coeFn_toLp,Lp.coeFn_smul (max (-(b p t)) 0) Φ] with x hx hx'
    change Φ x = φ x at hx
    simpa only [d,Pi.smul_apply,smul_eq_mul,hx,mul_comm] using hx'
  have ha : Cone.Background T T J (b ∘ π) := by
    refine ⟨fun k => hb.valid _,hb.compact,hb.inner,fun k => hb.common _,fun i => ?_⟩
    exact (hb.joint i).comp ((hπ.comp continuous_fst).prodMk continuous_snd)
  have hi := hb.inner
  rw [sub_self] at hi
  refine ⟨D,hd,?_,height_realization band tube dom hq hp h₀ hφ hper hin
    hπ hd ?_ hb.compact hi ?_ ha hw hf hT⟩
  · intro p
    filter_upwards [hval p] with t ht
    filter_upwards [ht] with x hx
    rw [hx,mul_comm (φ x),← add_mul]
    rcases le_total (b p t) 0 with h|h
    · rw [max_eq_left (neg_nonneg.mpr h),max_eq_right h,add_neg_cancel]
    · rw [max_eq_right (neg_nonpos.mpr h),max_eq_left h,add_zero]
  · intro p
    filter_upwards [hval p] with t ht
    exact ⟨fun _ => max (-(b p t)) 0,measurable_const,fun _ => le_max_right _ _,ht⟩
  · intro p
    filter_upwards [he p] with t ht
    intro hn
    have hz : b p t = 0 :=
      Function.notMem_support.mp fun hu => hn (hb.common p (subset_tsupport _ hu))
    simp [ht,d,hz]

end SingleControl.Theorems
