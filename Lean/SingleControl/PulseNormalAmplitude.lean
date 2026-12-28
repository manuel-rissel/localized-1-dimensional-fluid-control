module
public import SingleControl.PulseBackgroundConvergence

/-! # Reading the scalar amplitude from the prescribed normal trace -/

@[expose] public noncomputable section
namespace SingleControl.ImpulseGeneral.NormalProfile
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar.WallData (Wall)
open SingleControl.Cone.Rough (time)
open SingleControl.ImpulseGeneral.ExtensionBounds (JetSpace jet jet_path jet_mem)
open scoped ContDiff Topology

variable {Ω Γ : Set Plane} {dom : Domain Ω Γ} {c : Wall dom}
  {T b M : ℝ} {q a : ℝ → ℝ} {f : ℝ → ℝ → ℝ}

open scoped Classical in
/-- The coefficient is unobservable when the entire normal profile
vanishes. Choose zero in precisely that case. -/
def amplitude (q a : ℝ → ℝ) : ℝ → ℝ := if q = 0 then 0 else a

theorem amplitude_of_ne (hq : q ≠ 0) (a : ℝ → ℝ) : amplitude q a = a := by
  simp [amplitude,hq]

theorem amplitude_zero (a : ℝ → ℝ) : amplitude 0 a = 0 := by
  simp [amplitude]

theorem amplitude_product (q a : ℝ → ℝ) (t r : ℝ) :
    amplitude q a t * q r = a t * q r := by
  by_cases h : q = 0
  · simp [h]
  rw [amplitude_of_ne h]

theorem amplitude_support (hf : ∀ t r, f t r = a t * q r) :
    tsupport (amplitude q a) ⊆ tsupport f := by
  refine closure_mono fun t ht => ?_
  by_cases h : q = 0
  · simp [h,amplitude_zero] at ht
  rw [amplitude_of_ne h] at ht
  obtain ⟨r,hr⟩ := Function.ne_iff.mp h
  exact fun hz => (mul_ne_zero (show a t ≠ 0 from ht) hr)
    ((hf t r).symm.trans (congrFun hz r))

theorem amplitude_smooth (hs : ContDiff ℝ ∞ (Function.uncurry f))
    (hf : ∀ t r, f t r = a t * q r) : ContDiff ℝ ∞ (amplitude q a) := by
  by_cases h : q = 0
  · rw [h,amplitude_zero]
    exact contDiff_const
  obtain ⟨r,hr⟩ := Function.ne_iff.mp h
  have he : a = fun t => f t r / q r := by
    funext t
    rw [hf,mul_div_cancel_right₀ _ (show q r ≠ 0 from hr)]
  rw [amplitude_of_ne h,he]
  exact (hs.comp (contDiff_id.prodMk contDiff_const)).div_const _

theorem point (c : Wall dom) (hp : Function.Periodic q c.L) (hq : q ≠ 0) :
    ∃ r : Icc (0:ℝ) c.L, q r ≠ 0 := by
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hq
  obtain ⟨r,hr,he⟩ := c.covers (c.mem x)
  obtain ⟨n,hn⟩ := c.congr he.symm
  have he' : q x = q r := by rw [hn,hp.zsmul n r]
  exact ⟨⟨r,Ico_subset_Icc_self hr⟩,fun h => hx (he'.trans h)⟩

open scoped Classical in
def projection (c : Wall dom) (q : ℝ → ℝ) : JetSpace c.L →L[ℝ] ℝ :=
  if h : ∃ r : Icc (0:ℝ) c.L, q r ≠ 0 then
    (q h.choose)⁻¹ • (ContinuousMap.evalCLM ℝ (M := ℝ) h.choose).comp
      (ContinuousLinearMap.fst ℝ _ _)
  else 0

theorem project (hp : Function.Periodic q c.L) (hs : ContDiff ℝ ∞ (Function.uncurry f))
    (hf : ∀ t r, f t r = a t * q r) (t : ℝ) :
    projection c q (jet c hs t) = amplitude q a t := by
  by_cases h : q = 0
  · simp [h,projection,amplitude_zero]
  have hr := point c hp h
  rw [projection,dite_eq_left hr,amplitude_of_ne h]
  change (q hr.choose)⁻¹ * f t hr.choose = a t
  rw [hf,mul_comm,mul_assoc,mul_inv_cancel₀ hr.choose_spec,mul_one]

theorem amplitude_bound (hp : Function.Periodic q c.L)
    (hs : ContDiff ℝ ∞ (Function.uncurry f)) (hf : ∀ t r, f t r = a t * q r)
    {t : ℝ} (hm : ‖jet c hs t‖ ≤ M) : |amplitude q a t| ≤ ‖projection c q‖ * M := by
  rw [← Real.norm_eq_abs,← project hp hs hf]
  exact ((projection c q).le_opNorm _).trans (mul_le_mul_of_nonneg_left hm (norm_nonneg _))

theorem amplitude_off (hf : ∀ t r, f t r = a t * q r) (h : ∀ t ∈ Icc b T, f t = 0) :
    ∀ᵐ t ∂volume.restrict (Icc b T), amplitude q a t = 0 := by
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  by_cases hq : q = 0
  · simp [hq,amplitude_zero]
  obtain ⟨r,hr⟩ := Function.ne_iff.mp hq
  rw [amplitude_of_ne hq]
  exact (mul_eq_zero.mp ((hf t r).symm.trans (congrFun (h t ht) r))).resolve_right hr

def signal (c : Wall dom) (q : ℝ → ℝ) (hs : ContDiff ℝ ∞ (Function.uncurry f)) (T : ℝ) :
    Lp ℝ 2 (time T) :=
  (projection c q).compLpL 2 (time T) (jet_path c hs T)

theorem signal_ae (hp : Function.Periodic q c.L) (hs : ContDiff ℝ ∞ (Function.uncurry f))
    (hf : ∀ t r, f t r = a t * q r) (T : ℝ) :
    ⇑(signal c q hs T) =ᵐ[time T] amplitude q a := by
  filter_upwards [(projection c q).coeFn_compLpL (jet_path c hs T),
    (jet_mem c hs T).coeFn_toLp] with t ht he
  change signal c q hs T t = projection c q (jet_path c hs T t) at ht
  change jet_path c hs T t = jet c hs t at he
  rw [ht,he,project hp hs hf]

theorem signal_tendsto {w : ℕ → ℝ → ℝ → ℝ} (q : ℝ → ℝ)
    (hw : ∀ n, ContDiff ℝ ∞ (Function.uncurry (w n)))
    (hs : ContDiff ℝ ∞ (Function.uncurry f))
    (h : Tendsto (fun n => jet_path c (hw n) T) atTop (𝓝 (jet_path c hs T))) :
    Tendsto (fun n => signal c q (hw n) T) atTop (𝓝 (signal c q hs T)) :=
  (((projection c q).compLpL 2 (time T)).continuous.tendsto _).comp h

end SingleControl.ImpulseGeneral.NormalProfile
