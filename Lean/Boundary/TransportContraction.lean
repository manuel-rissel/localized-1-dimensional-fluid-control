module
public import Boundary.Switched

/-!
# Stability of switched transport in the initial vorticity

The incoming values cancel when two solutions use the same programme.
Each switch therefore transports their difference on the surviving
labels and sets it to zero elsewhere. The label map preserves area.
-/

@[expose] public noncomputable section

variable [spatialPair : LocalizedBoundary.GatePair]

namespace LocalizedBoundary
open Set Filter MeasureTheory Spatial Characteristics Switched

variable {Ω Γ : Set Plane} {c : Chart Ω Γ} {flow : SteadyFlow c}
  {S : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {a : E →ᵃ[ℝ] (Plane → ℝ)}

/-- Only the old labels contribute to the difference after a switch. -/
private theorem step_contraction (g : Stage Ω) (c : Chart Ω Γ) (b : Plane → ℝ)
    (t : ℝ) {u v : Plane → ℝ} (hu : Measurable u) (hv : Measurable v) :
    eLpNorm (g.step c b t u - g.step c b t v) 2 (volume.restrict Ω) ≤
      eLpNorm (u - v) 2 (volume.restrict Ω) := by
  have he : g.step c b t u - g.step c b t v = g.old.indicator ((u - v) ∘ g.F.symm) := by
    funext z
    by_cases hz : z ∈ g.old <;> simp [Stage.step, hz]
  have hm := (g.area.restrict_image_emb g.F.measurableEmbedding g.K).symm g.F
  rw [he, eLpNorm_indicator_eq_eLpNorm_restrict g.old_measurable,
    Stage.old, Measure.restrict_restrict_of_subset g.finish,
    eLpNorm_comp_measurePreserving (hu.sub hv).aestronglyMeasurable hm]
  exact eLpNorm_mono_measure _ (Measure.restrict_mono g.start le_rfl)

namespace SwitchedData

variable (d : SwitchedData flow S) (hd : Coordinates flow S)
  (ha : ∀ q : E, Continuous (a q) ∧ tsupport (a q) ⊆ Ioo 0 S ×ˢ Ioo (1/2) (3/4))

theorem terminal_ae (x : Vorticity Ω) (n : ℕ) (p : E) :
    ⇑(d.terminal hd x ha n p) =ᵐ[volume.restrict Ω] (d.stage n).run c (S/n) x (a p) n := by
  have : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.mpr ((measure_mono subset_closure).trans_lt
      hd.compact.measure_lt_top).ne
  exact (d.stage n).state_ae hd.opened.measurableSet x ha c (S/n) n p

/-- The transport endpoint is nonexpansive in its initial datum, with
constant one for every mesh and programme. -/
theorem terminal_contraction (x y : Vorticity Ω) (n : ℕ) (p : E) :
    ‖d.terminal hd x ha n p - d.terminal hd y ha n p‖ ≤ ‖x - y‖ := by
  let g := d.stage n
  let U (w : Vorticity Ω) := g.run c (S/n) w (a p)
  obtain ⟨M, hm, hb⟩ := value_bound c (ha p).1 (ha p).2
  have hm₀ (w : Vorticity Ω) (j : ℕ) : Measurable (U w j) :=
    (g.history hd.opened.measurableSet w (ha p).1 hm hb (S/n) j).1
  have hi (j : ℕ) : eLpNorm (U x j - U y j) 2 (volume.restrict Ω) ≤
      eLpNorm (⇑x - ⇑y) 2 (volume.restrict Ω) := by
    induction j with
    | zero => exact le_rfl
    | succ j ih =>
      exact (step_contraction g c (a p) (j * (S/n)) (hm₀ x j) (hm₀ y j)).trans ih
  rw [Lp.norm_def, Lp.norm_def]
  apply ENNReal.toReal_mono (Lp.memLp (x - y)).eLpNorm_ne_top
  rw [eLpNorm_congr_ae (Lp.coeFn_sub _ _), eLpNorm_congr_ae (Lp.coeFn_sub x y),
    eLpNorm_congr_ae ((d.terminal_ae hd ha x n p).sub (d.terminal_ae hd ha y n p))]
  exact hi n

/-- The endpoint inherits any common essential bound for the initial
vorticity and pointwise bound for incoming values. -/
theorem terminal_bounded (x : Vorticity Ω) (n : ℕ) (p : E) {M : ℝ} (hm : 0 ≤ M)
    (hx : ∀ᵐ z ∂volume.restrict Ω, |x z| ≤ M)
    (hb : ∀ t z, |value c (a p) t z| ≤ M) :
    ∀ᵐ z ∂volume.restrict Ω, |d.terminal hd x ha n p z| ≤ M := by
  obtain ⟨_, T, D, hT, hD, hsub, _, he, hn⟩ :=
    (d.stage n).history hd.opened.measurableSet x (ha p).1 hm hb (S/n) n
  have ht := (hT.restrict_image_emb T.measurableEmbedding D).symm T
  have hi := ht.quasiMeasurePreserving.ae (ae_restrict_of_ae_restrict_of_subset hsub hx)
  filter_upwards [d.terminal_ae hd ha x n p, ae_restrict_mem hd.opened.measurableSet,
    ae_restrict_of_ae ((ae_restrict_iff' (T.measurableSet_image.mpr hD)).mp hi)]
      with z hz hΩ hu
  rw [hz]
  by_cases h : z ∈ T '' D
  · have hv := hu h
    obtain ⟨r, hr, rfl⟩ := h
    rw [he r hr]
    simpa using hv
  exact hn z hΩ h

end SwitchedData
end LocalizedBoundary
