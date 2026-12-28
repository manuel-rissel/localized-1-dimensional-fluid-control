module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.ActuatorFormula
public import ControlFoundations.Profiles

/-! # Agreement with the physical chart, including all transition annuli -/

@[expose] public section
noncomputable section
namespace ControlFoundations.ActuatorFormula
open Set FlowAnalysis Registry PeriodicVortices Periodization
open RealSmoothSobolev TranslatedInteractions

abbrev Plane := ℝ × ℝ

theorem copy_eq {a : ℝ} (hs : a < 1/10) (x : Plane) (hx : ‖x‖ ≤ 3*a)
    {v : Plane → Plane} (hv : tsupport v ⊆ Metric.closedBall (0:Plane) (3*a)) :
    periodizeVector 1 v x = v x := by
  have hm : 3*a + ‖x‖ < 1 := by linarith
  have hb : ∀ p, v p ≠ 0 → ‖p‖ ≤ 3*a := by
    intro p hp
    simpa only [Metric.mem_closedBall,dist_zero_right] using hv (subset_tsupport v hp)
  exact Prod.ext
    (periodize_eq_of_support_margin zero_lt_one (fst_support_bound hb) x hm)
    (periodize_eq_of_support_margin zero_lt_one (snd_support_bound hb) x hm)

/-- On this entire square (and hence on the Euclidean disk inside it)
there is exactly the prescribed zero-extended field. -/
theorem chart {a : ℝ} (ha : 0 < a) (hs : a < 1/10)
    (x : Plane) (hx : ‖x‖ ≤ 3*a) (i : Fin 2) :
    period • (ControlFoundations.Profiles.profile ha i : Plane → Plane) x =
      formula (period*a) i (period • x) := by
  have hc : ‖c a‖ = a := ControlFoundations.Profiles.anchor_norm ha
  have hd : ‖d a‖ ≤ a := ControlFoundations.Profiles.seedCenter_norm_le ha
  fin_cases i
  · change period • periodizeVector 1 (RadialCutoffs.largeV true (a/2) (0:Plane).1 (0:Plane).2) x = A _ _
    rw [copy_eq hs x hx (ControlFoundations.Profiles.outerField_compact_support
      (show 0 < a/2 by positivity) (0:Plane) (by rw [norm_zero]; linarith))]
    exact outer a x
  · change period • (periodizeVector 1 (RadialCutoffs.largeV false (a/50)
        (c a).1 (c a).2) x +
      periodizeVector 1 (translate (d a) (Cutoff.smallW (a/1000))) x) = F _ _
    have hm : 0 < a/50 := by positivity
    have hr : 0 < a/1000 := by positivity
    rw [copy_eq hs x hx (ControlFoundations.Profiles.large_compact_support hm (c a) (by linarith)),
        copy_eq hs x hx (ControlFoundations.Profiles.seed_compact_support hr (d a) (by linarith)),
        smul_add,medium a (c a)]
    unfold translate
    rw [seed ha,scale_c,scale_d]
    rfl

end ControlFoundations.ActuatorFormula
