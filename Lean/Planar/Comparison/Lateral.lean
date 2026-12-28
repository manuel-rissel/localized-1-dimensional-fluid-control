module

public import Planar.Comparison.Lebesgue
public import Boundary.ReferenceWindow

/-! # Almost everywhere boundary information and arbitrary starting times -/

@[expose] public noncomputable section
namespace Planar.Comparison
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane}
set_option maxHeartbeats 1500000

variable {dom : Domain Ω Γ} {A B C L M R S T δ κ ν r q η a b : ℝ}
  {z : Scalar Ω} {e : ℝ → ℝ} {V : ℝ → Plane → Vec} {D : Drift Ω}
  {u : ℝ → Scalar Ω} {W : ℝ → H Ω} {f : ℝ → Plane → ℝ}
local notation "μΩ" => volume.restrict Ω
local notation "τ" => volume.restrict (Icc (0:ℝ) S)
open Metric

/-- Full support along the wall, the only property of the wall
measure needed for smooth traces. -/
def FullWall (Ω : Set Plane) (σ : Measure Plane) : Prop :=
  ∀ x ∈ frontier Ω, ∀ U ∈ 𝓝 x, σ U ≠ 0

theorem at_wall {σ : Measure Plane} (hσ : FullWall Ω σ) {g d : Plane → ℝ}
    (hc : Continuous g) (hd : Continuous d)
    (hh : ∀ᵐ y ∂σ, d y < r → |g y| ≤ η) :
    ∀ y ∈ frontier Ω, d y < r → |g y| ≤ η := by
  intro y hy h
  by_contra! hn
  have hu : {z | d z < r ∧ η < |g z|} ∈ 𝓝 y :=
    inter_mem (hd.continuousAt (gt_mem_nhds h)) (hc.abs.continuousAt (lt_mem_nhds hn))
  obtain ⟨x,⟨hd',hg'⟩,hx⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (hσ y hy _ hu) (ae_restrict_of_ae hh)
  exact hg'.not_ge (hx hd')

/-- The trace may be changed on exceptional times. This allows
pointwise comparison from bounds given only almost everywhere. -/
theorem lateral (dom : Domain Ω Γ) (p : WallPath κ S D u W f)
    (hM : 0 ≤ M) (hη : 0 ≤ η)
    (hu : ∀ᵐ t ∂τ, ∀ᵐ x ∂μΩ, |u t x| ≤ M)
    {d : ℝ → Plane → ℝ} (hd : ∀ t, Continuous (d t))
    {σ : Measure Plane} (hσ : FullWall Ω σ)
    (hf : ∀ᵐ t ∂τ, ∀ᵐ y ∂σ, d t y < r → |f t y| ≤ η) :
    ∃ g, WallPath κ S D u W g ∧ (∀ t, ∀ y ∈ frontier Ω, |g t y| ≤ M) ∧
      ∀ t, ∀ y ∈ frontier Ω, d t y < r → |g t y| ≤ η := by
  classical
  let G := fun t => ∀ y ∈ frontier Ω, |f t y| ≤ M ∧ (d t y < r → |f t y| ≤ η)
  have hG : ∀ᵐ t ∂τ, G t := by
    filter_upwards [trace_bound_ae dom p hu,p.gradient,hf] with t ht hp hf'
    exact fun y hy => ⟨ht y hy,at_wall hσ hp.1.continuous (hd t) hf' y hy⟩
  let g := fun t => if G t then f t else 0
  refine ⟨g,{ p with gradient := ?_ },?_,?_⟩
  · filter_upwards [hG,p.gradient] with t ht hp
    simpa only [g,ite_eq_left ht] using hp
  · intro t y hy
    by_cases h : G t
    · simpa only [g,ite_eq_left h] using (h y hy).1
    simpa only [g,ite_eq_right h,Pi.zero_apply,abs_zero] using hM
  intro t y hy h
  by_cases hi : G t
  · simpa only [g,ite_eq_left hi] using (hi y hy).2 h
  simpa only [g,ite_eq_right hi,Pi.zero_apply,abs_zero] using hη

/-- The discrepancy remains square integrable after restarting the
equation at a positive time. -/
theorem near_shift (hd : NearDrift D V e 1 S)
    (ha : 0 ≤ a) (hb : b ≤ S) :
    NearDrift (fun s => D (a+s)) (fun s => V (a+s)) (fun s => e (a+s)) 1 (b-a) := by
  have hm := shift_preserving (a := a) (b := b)
  have hsub : Icc a b ⊆ Icc 0 S := Icc_subset_Icc ha hb
  exact ⟨(hd.1.mono_measure (Measure.restrict_mono_set _ hsub)).comp_measurePreserving hm,
    hm.quasiMeasurePreserving.ae (ae_restrict_of_ae_restrict_of_subset hsub hd.2)⟩

theorem accumulated_shift (hd : NearDrift D V e 1 S)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ S) :
    accumulated (fun s => e (a+s)) (b-a) = accumulated e b - accumulated e a := by
  have hi {t : ℝ} (h : t ∈ Icc 0 S) : IntervalIntegrable e volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le h.1).mpr
      (IntegrableOn.mono_set (hd.1.integrable (by norm_num)) (Icc_subset_Icc_right h.2))
  unfold accumulated
  rw [intervalIntegral.integral_comp_add_left,add_zero,add_sub_cancel,
    intervalIntegral.integral_interval_sub_left (hi ⟨ha.trans hab,hb⟩) (hi ⟨ha,hab.trans hb⟩)]

end Planar.Comparison
