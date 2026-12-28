module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ScalarForcing.PressureProbe
public import ScalarForcing.Disk
public import ScalarForcing.Reflect
public import ScalarForcing.Pairing

/-! # A symmetric local test that detects exterior motion -/

@[expose] public section
noncomputable section
namespace ControlFoundations.ScalarForcing

open Set FlowAnalysis AdjointScalar DistributionAffine Disk
open KillingRigidity RotationPlane

/-- A symmetric bump strictly inside the seed disk detects exterior motion.
The smaller support leaves room for testing in the rest of the disk. -/
theorem probe {a : ℝ} (ha : 0 < a) (hs : a < 1/10) :
    ∃ q : localTests (region a), D4 q ∧ torque q q = 0 ∧
      tsupport (q : SchwartzMap (ℝ × ℝ) ℝ) ⊆ Metric.closedBall 0 (a/400) ∧
      ∀ c : ℝ × ℝ, (∀ p : ℝ × ℝ, a/400 < ‖p‖ → ‖p‖ < 1/2 →
        (velocity (per (region a) q) : (ℝ × ℝ) → (ℝ × ℝ)) p = c) → False := by
  have hsub : Metric.ball ((0:ℝ),(0:ℝ)) (a/10000) ⊆ region a := by
    intro p hp
    change p ∈ Metric.ball (0 : ℝ × ℝ) (a/10000) at hp
    rw [Metric.mem_ball,dist_zero_right] at hp
    change ‖E p‖ < a/200
    have h1 : |p.1| < a/10000 := by simpa using (norm_fst_le p).trans_lt hp
    have h2 : |p.2| < a/10000 := by simpa using (norm_snd_le p).trans_lt hp
    have h3 := sq_lt_sq.mpr (h1.trans_le (le_abs_self _))
    have h4 := sq_lt_sq.mpr (h2.trans_le (le_abs_self _))
    nlinarith [norm_E_sq p, norm_nonneg (E p)]
  obtain ⟨φ,hφ,_,hm,heven⟩ := symmetric_bump 0 (by positivity) hsub
  have ht : tsupport (φ : SchwartzMap (ℝ × ℝ) ℝ) ⊆ Metric.closedBall 0 (a/400) := by
    intro p hp
    have h : p ∈ Metric.ball (0 : ℝ × ℝ) (a/10000) := hφ hp
    rw [Metric.mem_ball] at h
    rw [Metric.mem_closedBall]
    linarith
  refine ⟨LocalMoments.mixed φ, Detection.mixed_four φ, torque_mixed_zero φ heven,
    (support_mixed φ).trans ht,?_⟩
  intro c hc
  apply pressureProbe_nonconstant (by positivity) (by linarith) φ ht hm (-c)
  intro p hp hp'
  rw [pressureProbe_eq]
  exact congrArg Neg.neg (hc p hp hp')

open RealSmoothSobolev TorusSobolev ForcedGeometry DistributionAffine2D

attribute [local irreducible] TorusSobolev.HasOrder

/-- The actual projected first-coordinate source and its self-convection
are available. Its exterior cannot be constant. Reflection in just the
second coordinate suffices for the cancellation of the torque. -/
theorem pressure_probe {m : ℕ} {A : Submodule ℝ (Sobolev (m:ℝ))} {a : ℝ}
    (H : Rules A) (ha : 0 < a) (hs : a < 1/10) (hm : SpareMotion A ha)
    (φ : localTests (region a))
    (heven : ∀ p : ℝ × ℝ, (φ : SchwartzMap (ℝ × ℝ) ℝ) (p.1,-p.2) =
      (φ : SchwartzMap (ℝ × ℝ) ℝ) p)
    (hsupp : tsupport (φ : SchwartzMap (ℝ × ℝ) ℝ) ⊆ Metric.closedBall 0 (a/400))
    (hφ : 0 < integralFunctional (region a) φ) :
    realize m (pressureProbe φ) ∈ A ∧ LocalInteraction.quadratic m (pressureProbe φ) ∈ A ∧
    ∀ c : ℝ × ℝ, (∀ p : ℝ × ℝ, a/400 < ‖p‖ → ‖p‖ < 1/2 →
      (pressureProbe φ : (ℝ × ℝ) → (ℝ × ℝ)) p = c) → False := by
  have hq := Detection.mixed_four φ
  have hb := (four_moments H ha hs (hm.pairs H hs) _ (balanced_quadratic (LocalMoments.mixed φ))
    (by rw [quadraticTest,torque_advect,torque_mixed_zero φ heven,neg_zero])).2
  rw [realize_quadratic] at hb
  refine ⟨?_,?_,pressureProbe_nonconstant (by positivity) (by linarith) φ hsupp hφ⟩
  · rw [pressureProbe_eq,map_neg]
    exact A.neg_mem (four_moments H ha hs (hm.pairs H hs) _ hq.1 hq.2).2
  · rw [pressureProbe_quadratic]
    exact hb

end ControlFoundations.ScalarForcing
