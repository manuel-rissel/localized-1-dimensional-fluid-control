module
public import SingleControl.PulseBackgroundJet
public import SingleControl.CalibrationGraph

/-! # Strong convergence of arclength data gives strong convergence of the wall input -/

@[expose] public noncomputable section
namespace SingleControl.ImpulseGeneral.ExtensionBounds
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Cone.Rough (time)
open Planar.WallData (Wall)
open scoped ContDiff Topology

variable {Ω Γ : Set Plane} {dom : Domain Ω Γ} {T : ℝ}
  {c : Wall dom} {f : ℝ → ℝ → ℝ}

abbrev JetSpace (L : ℝ) := C(Icc (0:ℝ) L,ℝ) × C(Icc (0:ℝ) L,ℝ) × C(Icc (0:ℝ) L,ℝ)

theorem smooth_arclength (hf : ContDiff ℝ ∞ (Function.uncurry f)) :
    ContDiff ℝ ∞ (Function.uncurry fun t => deriv (f t)) := by
  have he : (Function.uncurry fun t => deriv (f t)) = (fun z : ℝ × ℝ =>
      fderiv ℝ (Function.uncurry f) z (0,1)) := by
    ext ⟨t,s⟩
    have hh : HasDerivAt (fun r => (t,r)) (0,1) s :=
      (hasDerivAt_const s t).prodMk (hasDerivAt_id s)
    exact ((hf.differentiable (by simp) (t,s)).hasFDerivAt.comp_hasDerivAt s hh).deriv
  rw [he]
  exact (hf.fderiv_right (by simp)).clm_apply contDiff_const

theorem continuous_jet (c : Wall dom) (hf : ContDiff ℝ ∞ (Function.uncurry f)) :
    Continuous (jet c hf) := by
  have hs : Continuous (fun z : ℝ × Icc (0:ℝ) c.L => (z.1,(z.2 : ℝ))) :=
    continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  have h₀ : Continuous (fun t => (jet c hf t).1) :=
    ContinuousMap.continuous_of_continuous_uncurry _ (hf.continuous.comp hs)
  have h₁ : Continuous (fun t => (jet c hf t).2.1) :=
    ContinuousMap.continuous_of_continuous_uncurry _ ((smooth_arclength hf).continuous.comp hs)
  have h₂ : Continuous (fun t => (jet c hf t).2.2) :=
    ContinuousMap.continuous_of_continuous_uncurry _
      ((smooth_arclength (smooth_arclength hf)).continuous.comp hs)
  exact h₀.prodMk (h₁.prodMk h₂)

theorem jet_mem (c : Wall dom) (hf : ContDiff ℝ ∞ (Function.uncurry f)) (T : ℝ) :
    MemLp (jet c hf) 2 (time T) :=
  (continuous_jet c hf).continuousOn.memLp_of_subset_isCompact
    isCompact_Icc measurableSet_Icc (Subset.refl _)

def jet_path (c : Wall dom) (hf : ContDiff ℝ ∞ (Function.uncurry f)) (T : ℝ) :
    Lp (JetSpace c.L) 2 (time T) := (jet_mem c hf T).toLp _

def values (c : Wall dom) : JetSpace c.L →L[ℝ] Calibration.Wall c.L :=
  let r := projIcc 0 c.L c.positive.le
  let μ := volume.restrict (Ico (0:ℝ) c.L)
  let hr : MeasurePreserving r μ (μ.map r) := ⟨continuous_projIcc.measurable,rfl⟩
  let R := (Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 2) ℝ r hr).toContinuousLinearMap
  (R.comp (ContinuousMap.toLp 2 (μ.map r) ℝ)).comp (ContinuousLinearMap.fst ℝ _ _)

theorem values_ae (c : Wall dom) (hf : ContDiff ℝ ∞ (Function.uncurry f)) (t : ℝ) :
    ⇑(values c (jet c hf t)) =ᵐ[volume.restrict (Ico 0 c.L)] f t := by
  let r := projIcc 0 c.L c.positive.le
  let μ := volume.restrict (Ico (0:ℝ) c.L)
  have hr : MeasurePreserving r μ (μ.map r) := ⟨continuous_projIcc.measurable,rfl⟩
  let u := (jet c hf t).1
  have he := ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) (μ.map r) u
  refine (Lp.coeFn_compMeasurePreserving (ContinuousMap.toLp 2 (μ.map r) ℝ u) hr).trans ?_
  filter_upwards [hr.quasiMeasurePreserving.ae he,ae_restrict_mem measurableSet_Ico]
    with s hs hi
  rw [Function.comp_apply,hs]
  change f t (projIcc 0 c.L c.positive.le s) = f t s
  rw [projIcc_of_mem _ (Ico_subset_Icc_self hi)]

def signal (c : Wall dom) (hf : ContDiff ℝ ∞ (Function.uncurry f)) (T : ℝ) :
    Lp (Calibration.Wall c.L) 2 (time T) :=
  (values c).compLpL 2 (time T) (jet_path c hf T)

theorem signal_ae (c : Wall dom) (hf : ContDiff ℝ ∞ (Function.uncurry f)) (T : ℝ) :
    ∀ᵐ t ∂time T, ⇑(signal c hf T t) =ᵐ[volume.restrict (Ico 0 c.L)] f t := by
  filter_upwards [(values c).coeFn_compLpL (jet_path c hf T), (jet_mem c hf T).coeFn_toLp]
    with t ht hi
  change signal c hf T t = values c (jet_path c hf T t) at ht
  change jet_path c hf T t = jet c hf t at hi
  rw [ht,hi]
  exact values_ae c hf t

/-- Strong convergence in time of the three arclength derivatives of
orders zero through two, in the supremum norm on a full circuit. -/
theorem signal_tendsto {u : ℕ → ℝ → ℝ → ℝ} {c : Wall dom}
    (hu : ∀ n, ContDiff ℝ ∞ (Function.uncurry (u n)))
    (hf : ContDiff ℝ ∞ (Function.uncurry f))
    (h : Tendsto (fun n => jet_path c (hu n) T) atTop (𝓝 (jet_path c hf T))) :
    Tendsto (fun n => signal c (hu n) T) atTop (𝓝 (signal c hf T)) :=
  (((values c).compLpL 2 (time T)).continuous.tendsto _).comp h

theorem signal_trace (e : Planar.WallData.Extension c)
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) (hp : ∀ t, Function.Periodic (f t) c.L) (T : ℝ) :
    ∀ᵐ t ∂time T, ⇑(signal c hf T t) =ᵐ[volume.restrict (Ico 0 c.L)] lift e f t ∘ c.path := by
  filter_upwards [signal_ae c hf T] with t ht
  exact ht.trans (Eventually.of_forall fun s => (lift_trace e hp t s).symm)

theorem signal_quiet (c : Wall dom) (hf : ContDiff ℝ ∞ (Function.uncurry f))
    {b : ℝ} (hb : 0 ≤ b) (h : ∀ t ∈ Icc b T, f t = 0) :
    ∀ᵐ t ∂volume.restrict (Icc b T), signal c hf T t = 0 := by
  filter_upwards [ae_restrict_mem measurableSet_Icc,
    ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_left hb) (signal_ae c hf T)] with t ht he
  rw [h t ht] at he
  exact Lp.ext (he.trans (Lp.coeFn_zero ℝ 2 _).symm)

end SingleControl.ImpulseGeneral.ExtensionBounds
