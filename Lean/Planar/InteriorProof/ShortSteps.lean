module

public import Planar.InteriorProof.FreeLeg

/-! # Concatenation and the accumulated cost of a subdivision -/

@[expose] public noncomputable section
namespace Planar.Interior.Passage
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane}
set_option maxHeartbeats 1500000

open Seed
variable {K : Type} [MetricSpace K] {ν b s T h a c : ℝ}
    {F : ℝ → H Ω} {E : Submodule ℝ (X Ω)} {L M N : C(K,X Ω)}

/-- Induction over an interval using an arbitrary sufficiently fine mesh. -/
theorem subdivide (P : ℝ → ℝ → Prop) (hle : b ≤ T)
    (hr : ∀ t ∈ Icc b T, P t t)
    (ht : ∀ b' ∈ Icc b T, ∀ s ∈ Icc b' T, ∀ t ∈ Icc s T, P b' s → P s t → P b' t)
    {δ : ℝ} (hδ : 0 < δ)
    (step : ∀ s ∈ Icc b T, ∀ t ∈ Ioc s T, t-s < δ → P s t) : P b T := by
  let y (n : ℕ) := min T (b + (n:ℝ)*(δ/2))
  have hy (n : ℕ) : y n ∈ Icc b T :=
    ⟨le_min hle (le_add_of_nonneg_right (by positivity)), min_le_left _ _⟩
  have hp (n : ℕ) : P b (y n) := by
    induction n with
    | zero => simpa [y, min_eq_right hle] using hr b ⟨le_rfl,hle⟩
    | succ n ih =>
      have h : b + ((n+1:ℕ):ℝ)*(δ/2) = b + (n:ℝ)*(δ/2) + δ/2 := by push_cast; ring
      have hm : y n ≤ y (n+1) := by
        unfold y
        rw [h]
        exact min_le_min_left _ (le_add_of_nonneg_right (by positivity))
      rcases hm.eq_or_lt with he|hl
      · rw [← he]
        exact ih
      refine ht b ⟨le_rfl,hle⟩ (y n) (hy n) (y (n+1)) ⟨hl.le,(hy _).2⟩ ih
        (step _ (hy n) _ ⟨hl,(hy _).2⟩ ?_)
      have hb' : b + (n:ℝ)*(δ/2) < T := by
        by_contra! hn
        rw [show y n = T from min_eq_left hn] at hl
        exact (not_lt.mpr (hy _).2) hl
      have hu : y (n+1) ≤ b + ((n+1:ℕ):ℝ)*(δ/2) := min_le_right _ _
      rw [show y n = _ from min_eq_right hb'.le]
      linarith
  obtain ⟨n, hn⟩ := exists_nat_gt ((T-b)/(δ/2))
  have he : y n = T := min_eq_left (by linarith [(div_lt_iff₀ (half_pos hδ)).mp hn])
  exact he ▸ hp n

/-- A strict estimate on a compact family tolerates a small common
perturbation parameter. -/
theorem uniform_lt {E : Type*} [TopologicalSpace E] {A : Set E}
    (hs : IsCompact A) {f : ℝ → E → ℝ}
    (hc : Continuous (Function.uncurry f)) {m : ℝ} (ha : ∀ x ∈ A, f 0 x < m) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ x ∈ A, f t x < m := by
  apply hs.eventually_forall_of_forall_eventually
  intro x hx
  exact (hc.continuousAt (x := (0,x))).eventually (gt_mem_nhds (ha x hx))

theorem append {D R d r : ℝ} (p : Schedule ν F E b L s M D R)
    (q : Schedule ν F E s M T N d r) :
    Schedule ν F E b L T N (D+d) (R+r) := by
  induction q with
  | start => simpa using p
  | jump _ hz B ih => exact (ih p).jump hz B
  | free _ h hd hr he ih =>
    rw [← add_assoc,← add_assoc]
    exact (ih p).free h hd hr he

theorem shift_force {t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T)
    (hf : MemLp F 2 (volume.restrict (Icc 0 T))) :
    MemLp (fun u => F (s+u)) 2 (volume.restrict (Icc 0 (t-s))) := by
  have h := hf.mono_measure (Measure.restrict_mono_set _ (Icc_subset_Icc_right ht))
  simpa only [sub_sub_cancel] using
    Free.shift_force h (sub_nonneg.mpr hst) (sub_le_self _ hs)

/-- The two accumulated costs are additive on adjacent physical legs. -/
def exponent (a h s t : ℝ) : ℝ := 2 * ((t-s) * (a/h))

def cost (ν h c : ℝ) (F : ℝ → H Ω) (s t : ℝ) : ℝ :=
  (t-s) * (c^2/h) + (1/ν) * (∫ u in s..t, ‖F u‖^2)

theorem exponent_add (a h s r t : ℝ) :
    exponent a h s r + exponent a h r t = exponent a h s t := by
  unfold exponent
  ring

theorem cost_add {r t : ℝ} (hs : 0 ≤ s) (hsr : s ≤ r) (hrt : r ≤ t) (ht : t ≤ T)
    (hf : MemLp F 2 (volume.restrict (Icc 0 T))) :
    cost ν h c F s r + cost ν h c F r t = cost ν h c F s t := by
  have hi : IntegrableOn (fun u => ‖F u‖^2) (Icc 0 T) := hf.integrable_norm_pow (by norm_num)
  have h₁ := (intervalIntegrable_iff_integrableOn_Icc_of_le hsr).mpr
    (hi.mono_set (Icc_subset_Icc hs (hrt.trans ht)))
  have h₂ := (intervalIntegrable_iff_integrableOn_Icc_of_le hrt).mpr
    (hi.mono_set (Icc_subset_Icc (hs.trans hsr) ht))
  unfold cost
  rw [← intervalIntegral.integral_add_adjacent_intervals h₁ h₂]
  ring

theorem cost_nonneg (hν : 0 < ν) (hh : 0 < h) (hs : s ≤ T) (c : ℝ) (F : ℝ → H Ω) :
    0 ≤ cost ν h c F s T := by
  have hi : 0 ≤ ∫ u in s..T, ‖F u‖^2 := intervalIntegral.integral_nonneg hs (fun _ _ => sq_nonneg _)
  unfold cost
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr hs) (by positivity)) (mul_nonneg (by positivity) hi)

end Planar.Interior.Passage
