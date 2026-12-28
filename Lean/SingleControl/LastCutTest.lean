module
public import SingleControl.LastCutRead
public import Boundary.ColdStart
public import Boundary.GradientResidual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Strong convergence on smooth tests in a varying drift -/
@[expose] public noncomputable section
namespace SingleControl.Cut
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology ContDiff
set_option maxHeartbeats 600000

variable {Ω Γ : Set Plane} {Z : Plane → Plane} {A L b ν δ ε : ℝ}
  {ψ : Plane → ℝ} {F : ℝ → H Ω} {x : X Ω}
local notation "μ" => volume.restrict Ω


variable (g : Switched.Generator Z A)
    (hg : ContDiff ℝ ∞ (fun p : ℝ × Plane => g.Φ p.1 p.2))


theorem Passage.test_bound (p : Passage Ω) (ho : IsOpen Ω) (q : TestSpace Ω) :
    ∃ M : ℝ, 0 ≤ M ∧ (∀ᵐ x ∂μ, |q.val x| ≤ M) ∧
      (∀ᵐ x ∂μ, |p.operator ho q.val x| ≤ M) := by
  obtain ⟨hs,hk,_,he⟩ := representative_represents q
  obtain ⟨M,hM⟩ := hk.exists_bound_of_continuous hs.continuous
  have hm := (norm_nonneg _).trans (hM 0)
  refine ⟨M,hm,?_,?_⟩
  · filter_upwards [he] with x hx
    rw [← hx,← Real.norm_eq_abs]
    exact hM x
  have ha : ⇑(p.operator ho q.val) =ᵐ[μ] p.apply (representative Ω q) :=
    (p.act_ae ho q.val).trans (p.congr ho he.symm)
  filter_upwards [ha] with x hx
  rw [hx,Passage.apply]
  by_cases hi : x ∈ p.active
  · rw [indicator_of_mem hi,← Real.norm_eq_abs]
    exact hM _
  rw [indicator_of_notMem hi,abs_zero]
  exact hm

include hg in
theorem passive_test (dom : Domain Ω Γ) (hZ : ContDiff ℝ ∞ Z) (hL : 0 < L)
    (q : TestSpace Ω) (hν : 0 < ν)
    {D : ℝ → Drift Ω} {e : ℝ → ℝ → ℝ}
    (hd : ∀ᶠ δ in 𝓝[>] 0, NearDrift (D δ) (speed Z L) (e δ) 1 1)
    (he : Tendsto (fun δ => accumulated (e δ) 1) (𝓝[>] 0) (𝓝 0))
    {u : ℝ → ℝ → Scalar Ω}
    (hu : ∀ᶠ δ in 𝓝[>] (0:ℝ), ∃ W, WallPath (δ*ν) 1 (D δ) (u δ) W
        (fun _ _ => 0) ∧ u δ 0 = q.val) :
    Tendsto (fun δ => u δ 1) (𝓝[>] 0)
      (𝓝 ((last g dom.isOpen L hL.le).operator dom.isOpen q.val)) := by
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr dom.bounded.measure_lt_top.ne
  let p := last g dom.isOpen L hL.le
  let k := p.operator dom.isOpen q.val
  obtain ⟨M,hm,hi,hk⟩ := p.test_bound dom.isOpen q
  obtain ⟨hmeas,habs,hpoint⟩ := window_limit dom hν zero_lt_one hm
    (cut_windows g hg dom hZ hL q hν hd) hi (fun _ _ _ _ => by rwa [abs_zero]) (fun _ => hk) hu
  let w := fun δ y => (u δ 1-k : Scalar Ω) y
  have hw : Tendsto (fun δ => ∫ y in Ω, (w δ y)^2) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_iff_seq_tendsto.mpr ?_
    intro s hs
    exact bounded_scalar_recovery (w := w ∘ s) hs (he.comp hs)
      (hs.eventually hmeas) (hs.eventually habs) (hpoint s hs)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hnorm (δ : ℝ) : ‖u δ 1 - k‖ ^ 2 = ∫ y in Ω, (w δ y)^2 := by
    rw [Lp.norm_sq_eq_integral_norm_sq]
    simp only [Real.norm_eq_abs,sq_abs,w]
  simp_rw [← hnorm] at hw
  simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using hw.sqrt

end SingleControl.Cut
