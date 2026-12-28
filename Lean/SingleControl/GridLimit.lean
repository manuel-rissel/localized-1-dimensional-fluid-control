module
public import SingleControl.GraphTests
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Weak approximation of couplings on a metric domain -/
@[expose] public noncomputable section
namespace SingleControl.Grid
open MeasureTheory Set Filter
open scoped Topology

variable {X Y : Type} [MeasurableSpace X] [MetricSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {A : Set (X → X)} {r s : Y → X}

structure Tiling (μ : Measure X) (A : Set (X → X)) (ε : ℝ) where
  I : Type
  [finite : Fintype I]
  [dec : DecidableEq I]
  label : X → Option I
  center : I → X
  v : ℝ
  positive : 0 < v
  equal : EqualCells μ v label
  small : ∀ x i, label x = some i → dist x (center i) < ε
  outside : μ.real (hole label) ≤ ε
  moves : Refinements (μ := μ) (I := I) (A := A) (v := v) (a := label)

attribute [instance] Tiling.finite Tiling.dec

structure Trial (h : X → ℝ) (M : ℝ) : Prop where
  meas : Measurable h
  bound : ∀ x, |h x| ≤ M
  uniform : UniformContinuous h

theorem Trial.eventually {h : X → ℝ} {M δ : ℝ} (hh : Trial h M)
    {ε : ℕ → ℝ} (G : ∀ n, Tiling μ A (ε n)) (he : Tendsto ε atTop (𝓝 0)) (hd : 0 < δ) :
    ∀ᶠ n in atTop, Test (G n).label h (h ∘ (G n).center) M δ := by
  obtain ⟨d,hp,hc⟩ := Metric.uniformContinuous_iff.mp hh.uniform δ hd
  filter_upwards [he.eventually (gt_mem_nhds hp)] with n hn
  refine ⟨hh.meas,hh.bound,fun _ => hh.bound _,fun x i hx => ?_⟩
  rw [← Real.dist_eq]
  exact (hc (((G n).small x i hx).trans hn)).le

variable [IsFiniteMeasure μ] [IsFiniteMeasure ν]

theorem weak_limit (hi : id ∈ A) (hm : ∀ f ∈ A, ∀ g ∈ A, f ∘ g ∈ A)
    (hr : MeasurePreserving r ν μ) (hs : MeasurePreserving s ν μ)
    (ha : ∀ ε : ℝ, 0 < ε → Nonempty (Tiling μ A ε)) :
    ∃ f : ℕ → X → X, (∀ n, f n ∈ A ∧ MeasurePreserving (f n) μ μ) ∧
      ∀ {M : ℝ} {h g : X → ℝ}, 0 ≤ M → Trial h M → Trial g M →
        Tendsto (fun n => ∫ x, h x * g (f n x) ∂μ) atTop
          (𝓝 (∫ y, h (r y) * g (s y) ∂ν)) := by
  obtain ⟨ε,_,hpos,hlim⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  let G (n : ℕ) := Classical.choice (ha (ε n) (hpos n))
  choose f hf hp ht using fun n =>
    (G n).moves.test (G n).equal (G n).positive hi hm hr hs (hpos n)
  refine ⟨f,fun n => ⟨hf n,hp n⟩,?_⟩
  intro M h g hM hh hg
  refine Metric.tendsto_nhds.mpr fun η hη => ?_
  have hp' : 0 < 4*μ.real univ*M + 6*M^2 + 1 := by positivity
  let δ := η / (4*μ.real univ*M + 6*M^2 + 1)
  have hδ : 0 < δ := div_pos hη hp'
  filter_upwards [hh.eventually G hlim hδ,hg.eventually G hlim hδ,
    hlim.eventually (gt_mem_nhds hδ)] with n hn kn hd
  rw [Real.dist_eq]
  apply (ht n hM hδ.le hn kn).trans_lt
  have hl : μ.real (hole (G n).label) < δ := (G n).outside.trans_lt hd
  have he : δ * (4*μ.real univ*M + 6*M^2 + 1) = η := div_mul_cancel₀ _ hp'.ne'
  have hu : ε n + 5*μ.real (hole (G n).label) ≤ 6*δ := by linarith
  linarith [mul_le_mul_of_nonneg_right hu (sq_nonneg M)]

end SingleControl.Grid
