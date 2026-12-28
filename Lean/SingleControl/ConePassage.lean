module
public import SingleControl.ConeTails
public import SingleControl.ConeStrip
public import SingleControl.PulseMoment

/-! # Passing from short pulse limits to the boundary cone -/

@[expose] public noncomputable section
namespace SingleControl.Cone
open Set MeasureTheory Filter SingleControl.Pulse
open scoped Topology ENNReal unitInterval
set_option maxHeartbeats 720000


open Transition

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {q w : α → ℝ} {R : ℝ}

/-- Passing from the terminal profiles of classical cells to generators
in the closed cone. Only pointwise convergence of the rescaled terminal
fields and the first moment of their limit are required. -/
theorem trace_of_cells (hw : Measurable w) (hw₂ : MemLp w 2 μ) (hq : Measurable q)
    (hb : ∀ᵐ x ∂μ, |q x| ≤ R)
    {b : ℕ → ℝ → ℝ} {m : ℕ → ℝ}
    (c : ∀ i r, Cell (b i) r) (hs : ∀ i, Shape (b i)) (hm : ∀ i, 0 ≤ m i)
    {B U : ℝ} (hwall : ∀ i, ∀ r : ℝ, |r| ≤ R → ∀ t ∈ Icc (0:ℝ) 1,
      Cell.wallPosition (b i) r t ≤ U)
    (hu : ∀ i, ∀ t ∈ Icc (0:ℝ) 1, |m i*b i t| ≤ B)
    {g : ℝ → ℝ} (hg : Measurable g)
    (hy : ∀ r : ℝ, |r| ≤ R → ∃ Y : ℝ → ℝ,
      (∀ᵐ z ∂volume.restrict (Ioi (0:ℝ)),
        Tendsto (fun i => m i * (c i r).H 1 z) atTop (𝓝 (Y z))) ∧
      (∫ z in Ioi (0:ℝ), z * Y z) = g r) :
    Trace (boundary μ q w) q w g := by
  let ν := weighted μ q w
  have : IsFiniteMeasure ν := finite_weighted q hw₂
  let M := ∫ z in Ioi (0:ℝ), momentEnvelope (B+U+1) z
  let f := fun i r => m i * (c i r).moment
  have hc (i : ℕ) : Continuous (f i) :=
    continuous_const.mul (Cell.moment_continuous (c i) (hs i))
  have hbd (i : ℕ) (r : ℝ) (hr : |r| ≤ R) : |f i r| ≤ M :=
    moment_bound (c i r) (hs i) (hwall i r hr) (hu i)
  have ht (r : ℝ) (hr : |r| ≤ R) : Tendsto (fun i => f i r) atTop (𝓝 (g r)) := by
    obtain ⟨Y,hy',he⟩ := hy r hr
    rw [← he]
    exact moment_limit (fun i => c i r) hs (fun i => hwall i r hr) hu hy'
  have hr : ∀ᵐ r ∂ν, |r| ≤ R := weighted_bound hw hq hb
  let C := (boundary μ q w).preimage (pull μ hw hq).toContinuousLinearMap
  have hgen (i : ℕ) : Contains C (fun r => (c i r).moment) := by
    let F := fun r => (c i r).moment
    have hF := Cell.moment_continuous (c i) (hs i)
    obtain ⟨K,hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (s := Icc (-R) R) hF.continuousOn
    have hp : MemLp F 2 ν := MemLp.of_bound hF.aestronglyMeasurable K
      (hr.mono fun _ h => hK _ (abs_le.mp h))
    refine ⟨hp.toLp F,?_,hp.coeFn_toLp⟩
    have hG : pull μ hw hq (hp.toLp F) ∈ generators μ q w := by
      refine ⟨1,zero_lt_one,b i,hs i,c i,?_⟩
      filter_upwards [pull_congr hw hq hp.coeFn_toLp] with x he
      have h' : (c i (1 * q x)).moment = (c i (q x)).moment :=
        congrArg (fun z => (c i z).moment) (one_mul _)
      rw [he,h',one_mul]
    exact fun _ h => h hG
  apply (trace_iff hw hq hg).mpr
  refine Contains.bounded hg (f := f) (l := atTop)
    (Eventually.of_forall fun i => (hgen i).scale (hm i))
    (hr.mono fun r h => ht r h) (B := M) ?_ ?_
  · exact hr.mono fun r h => le_of_tendsto (ht r h).abs
      (Eventually.of_forall fun i => hbd i r h)
  · exact Eventually.of_forall fun i => hr.mono fun r h => hbd i r h


/-- The fixed-depth statement in scalar variables. The first
ramp has precisely the data used in `Transition.first_cell_limit`.
The normalization divides out the strip mass constant c₀. The proof
for the strip law is in `ConeDirections`. -/
def ShortPulses (τ : Measure I) (R : ℝ) : Prop :=
  ∀ n k : ℕ, k ≤ n → ∀ᶠ ρ in 𝓝[>] (0:ℝ), ∀ᶠ D : ℝ in atTop,
    ∃ (b : ℕ → ℝ → ℝ) (l : ℕ → ℝ) (B U : ℝ)
      (hf : ∀ i, First (b i) (1/2) (1/D) (l i)), Tendsto l atTop (𝓝 0) ∧
      (∀ i, ∀ r : ℝ, |r| ≤ R → ∀ t ∈ Icc (0:ℝ) 1, Cell.wallPosition (b i) r t ≤ U) ∧
      (∀ i, ∀ t ∈ Icc (0:ℝ) 1, |(l i)^2 / (1/D)^2 / Transition.mass * b i t| ≤ B) ∧
      ∀ r : ℝ, |r| ≤ R → ∃ Y : ℝ → ℝ,
        (∀ᵐ z ∂volume.restrict (Ioi (0:ℝ)),
          Tendsto (fun i => (l i)^2 / (1/D)^2 / Transition.mass * ((hf i).admissible.cells r).H 1 z) atTop (𝓝 (Y z))) ∧
        (∫ z in Ioi (0:ℝ), z * Y z) = -(max r 0) * strip τ D ρ r (cuts n k)

variable {τ : Measure I} [IsProbabilityMeasure τ]

theorem ShortPulses.strips (h : ShortPulses τ R)
    (hw : Measurable w) (hw₂ : MemLp w 2 μ) (hq : Measurable q)
    (hb : ∀ᵐ x ∂μ, |q x| ≤ R) : StripCuts τ μ q w := by
  intro n k hk
  filter_upwards [h n k hk] with ρ hρ
  filter_upwards [hρ] with D hD
  obtain ⟨b,l,B,U,hf,_,hw',hu,hy⟩ := hD
  let m := fun i => (l i)^2 / (1/D)^2 / Transition.mass
  have hm (i) : 0 ≤ m i :=
    div_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _)) Transition.mass_pos.le
  exact trace_of_cells hw hw₂ hq hb (fun i => (hf i).admissible.cells)
    (fun i => (hf i).admissible) hm hw' hu
    ((measurable_id.max measurable_const).neg.mul (strip_measurable τ _ _ _)) hy

theorem ShortPulses.ray (h : ShortPulses τ R)
    (hw : Measurable w) (hw₂ : MemLp w 2 μ) (hq : Measurable q)
    (hR : 0 ≤ R) (hb : ∀ᵐ x ∂μ, |q x| ≤ R)
    {s : ℝ} (hs : |s| = 1) (F : ℝ → ℝ) (hc : Continuous F) (hf : ∀ x, 0 ≤ F x)
    (hsupp : tsupport F ⊆ Ioi 0) :
    Trace (boundary μ q w) q w (fun r => -s * F (s*r)) :=
  ray_of_strips hw hw₂ hq hR hb (h.strips hw hw₂ hq hb)
    (h.strips hw hw₂ hq.neg (by simpa using hb)) hs F hc hf hsupp

theorem ShortPulses.identify (h : ShortPulses τ R)
    (hw : Measurable w) (hw₂ : MemLp w 2 μ) (hq : Measurable q)
    (hR : 0 ≤ R) (hb : ∀ᵐ x ∂μ, |q x| ≤ R) :
    (boundary μ q w).carrier =
      (pull μ hw hq) '' {H : Space (weighted μ q w) |
        ∀ᵐ r ∂weighted μ q w, r * H r ≤ 0 ∧ (r = 0 → H r = 0)} :=
  exact_of_strips hw hw₂ hq hR hb (h.strips hw hw₂ hq hb)
    (h.strips hw hw₂ hq.neg (by simpa using hb))

end SingleControl.Cone
