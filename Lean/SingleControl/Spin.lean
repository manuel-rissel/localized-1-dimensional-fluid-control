module
public import SingleControl.BoxCutoff
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! # A single flow interchanges the two halves of a rectangle on an entire band -/
@[expose] public noncomputable section
namespace SingleControl.Hamilton.Box
open Real LocalizedBoundary LocalizedBoundary.Spatial Set Filter MeasureTheory
open scoped ContDiff Topology

variable (B : Box) {Ω : Set Plane} {m : ℕ} {ψ : Plane → ℝ}

theorem energy_pow (hm : 0 < m) (x : Plane) : (B.energy m x)^m = B.power m x := by
  have hp : (m:ℝ) ≠ 0 := by positivity
  rw [energy,← Real.rpow_mul_natCast (B.power_nonneg m x),
    inv_mul_cancel₀ hp,Real.rpow_one]

theorem spin (hm : 0 < m) (hΩ : B.rect ⊆ Ω) (g : Extension.Flow (closure Ω) ψ)
    (hψ : ContDiff ℝ ∞ ψ) {l u : ℝ} (hl : 0 < l) (hu : u < 1)
    (ha : EqOn ψ (B.energy m) (B.power m ⁻¹' Icc l u))
    {x : Plane} (hx : B.power m x ∈ Ioo l u) :
    g.Φ (B.halfTime (density m)) x = B.o + B.o - x := by
  have hp := hl.trans hx.1
  have hn : x ≠ B.o := by
    intro he
    simp [he,power,zero_pow hm.ne'] at hp
  let e := B.energy m x
  have he : 0 < e := Real.rpow_pos_of_pos hp _
  let r := radius (density m) e
  have heq (s) : B.power m (B.point s (r s)) = B.power m x := by
    unfold r
    rw [← B.energy_pow hm,B.energy_value hm,radius_sq (positive m) he,
      div_mul_cancel₀ _ (positive m s).ne']
    exact B.energy_pow hm _
  have hin (s) : B.point s (r s) ∈ closure Ω :=
    subset_closure (hΩ (B.inside ((heq s).trans_lt (hx.2.trans hu))))
  have hrad (s) : ∀ᶠ d in 𝓝 (r s), ψ (B.point s d) = d^2 * density m s := by
    have hc : Continuous (fun d => B.power m (B.point s d)) :=
      (B.power_smooth m).continuous.comp (show Continuous (B.point s) from
        continuous_const.add (continuous_id.smul continuous_const))
    have hh := (hc.tendsto (r s)).eventually
      (isOpen_Ioo.mem_nhds (show B.power m (B.point s (r s)) ∈ Ioo l u by rw [heq]; exact hx))
    filter_upwards [hh] with d hd
    exact (ha (show B.point s d ∈ _ from Ioo_subset_Icc_self hd)).trans (B.energy_value hm s d)
  obtain ⟨t,d,hd,ht⟩ := B.ray_exists hn
  have hd' : r t = d := by
    have hr : e = d^2 * density m t := (congrArg (B.energy m) ht.symm).trans (B.energy_value hm t d)
    rw [show r t = √(e / density m t) from rfl,hr,
      mul_div_cancel_right₀ _ (positive m t).ne',Real.sqrt_sq hd.le]
  have ht' : B.point t (radius (density m) e t) = x := by rw [← ht,← hd']
  simpa only [ht'] using B.half_turn g hψ (positive m) (smooth m) (periodic m) he hin hrad t

end SingleControl.Hamilton.Box
