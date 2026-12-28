module
public import SingleControl.Theorems.CalibrationSamples
public import SingleControl.Theorems.CalibrationProduct
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Weak convergence for spatial packets with moving sampled time amplitudes -/

@[expose] public noncomputable section
namespace SingleControl.Calibration
open Set Filter Topology MeasureTheory Real LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse.Cartesian SingleControl.Cone.Rough
open Planar.ArcControl SingleControl.Pulse
open scoped ENNReal InnerProductSpace ContDiff

variable {a b L : ℝ} {N : ℕ → ℕ} {h : ℕ → ℝ} {s : ∀ i, Fin (N i) → ℝ}
  {β : ℝ → ℝ} {β' : ℕ → ℝ → ℝ}

theorem windowCoefficient_mem (a b : ℝ) (hc : Continuous β) :
    MemLp β 2 (volume.restrict (Ioc a b)) := by
  obtain ⟨D,hD⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn hc.continuousOn
  exact MemLp.of_bound hc.aestronglyMeasurable D
    ((ae_restrict_mem measurableSet_Ioc).mono fun t ht => hD t (Ioc_subset_Icc_self ht))

theorem heldCoefficient_strong
    (ht : Tendsto h atTop (𝓝[>] 0)) (hn : ∀ᶠ i in atTop, a + N i*h i = b)
    (hs : ∀ᶠ i in atTop, ∀ j, s i j ∈ Ioc (a+h i*j.val) (a+h i*j.val+h i))
    (hc : Continuous β) (hu : TendstoUniformlyOn β' β atTop (Icc a b)) :
    Tendsto (fun i => (heldCoefficient_mem a b (h i) (s i) (β' i)).toLp _) atTop
      (𝓝 ((windowCoefficient_mem a b hc).toLp _)) := by
  let μ := volume.restrict (Ioc a b)
  let D : ℝ →L[ℝ] Lp ℝ 2 μ := Lp.constL 2 μ ℝ
  let q := (windowCoefficient_mem a b hc).toLp _
  let u := fun i => (heldCoefficient_mem a b (h i) (s i) (β' i)).toLp _
  have hv := heldCoefficient_uniform ht hn hs hc hu
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp (D.continuous.continuousAt (x := 0)) ε he
  have hl : ‖Lp.const 2 μ (δ/2)‖ < ε := by
    have hh := hd (x := δ/2) (by rw [Real.dist_eq,sub_zero,abs_of_pos (by positivity)]; linarith)
    rwa [map_zero,dist_zero_right] at hh
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hv (δ/2) (by positivity)] with n hn
  change dist (u n) q < ε
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (Lp.norm_le_norm_of_ae_le ?_) hl
  filter_upwards [ae_restrict_mem measurableSet_Ioc,(windowCoefficient_mem a b hc).coeFn_toLp,
    (heldCoefficient_mem a b (h n) (s n) (β' n)).coeFn_toLp,
    Lp.coeFn_sub (u n) q,Lp.coeFn_const 2 μ (δ/2)] with t ht hq hu' hd' hc'
  rw [hd',Pi.sub_apply,hc',← dist_eq_norm,dist_comm]
  rw [show q t = _ from hq,show u n t = _ from hu']
  exact (hn t ht).le.trans (le_abs_self _)

/-- Step value on cell j times the common wall profile. -/
def heldWall (a b h : ℝ) {n : ℕ} (s : Fin n → ℝ) (β : ℝ → ℝ) (w : Wall L) :
    WallSpaceTime (volume.restrict (Ioc a b)) L :=
  wallTensor ((heldCoefficient_mem a b h s β).toLp _) w

theorem heldWall_ae (a b h : ℝ) {n : ℕ} (s : Fin n → ℝ) (β : ℝ → ℝ) (w : Wall L) :
    ⇑(heldWall a b h s β w) =ᵐ[(volume.restrict (Ioc a b)).prod
      (volume.restrict (Ico (0:ℝ) L))] fun z => heldCoefficient a h s β z.1 * w z.2 := by
  filter_upwards [wallTensor_ae ((heldCoefficient_mem a b h s β).toLp _) w,
    Measure.quasiMeasurePreserving_fst.ae (heldCoefficient_mem a b h s β).coeFn_toLp] with z hz he
  exact hz.trans (congrArg (· * w z.2) he)

theorem heldWall_weak
    (ht : Tendsto h atTop (𝓝[>] 0)) (hn : ∀ᶠ i in atTop, a + N i*h i = b)
    (hs : ∀ᶠ i in atTop, ∀ j, s i j ∈ Ioc (a+h i*j.val) (a+h i*j.val+h i))
    (hc : Continuous β) (hu : TendstoUniformlyOn β' β atTop (Icc a b))
    {w : ℕ → Wall L} {e : Wall L} {C : ℝ} (ψ : Wall L) (hb : ∀ᶠ i in atTop, ‖w i‖ ≤ C)
    (hw : ∀ φ : Wall L, Tendsto (fun i => ⟪w i,φ⟫_ℝ) atTop (𝓝 ⟪e,φ⟫_ℝ))
    (z : WallSpaceTime (volume.restrict (Ioc a b)) L) :
    Tendsto (fun i => ⟪heldWall a b (h i) (s i) (β' i) (ψ + w i),z⟫_ℝ) atTop
      (𝓝 ⟪wallTensor ((windowCoefficient_mem a b hc).toLp _) (ψ + e),z⟫_ℝ) :=
  wallTensor_tendsto ψ (heldCoefficient_strong ht hn hs hc hu) hb hw z

end SingleControl.Calibration
