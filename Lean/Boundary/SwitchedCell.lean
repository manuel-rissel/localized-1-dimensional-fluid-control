module

public import Boundary.Volume
public import Boundary.SwitchedScalar

/-!
# The exact one-cell pairing

The scalar field is transported by the inverse terminal maps. On the old
particles the forward map preserves area. On the incoming particles the
inlet Jacobian supplies the missing factor of the normalized density.
These two disjoint contributions give the pairing used in the particle
estimate, for arbitrary representatives of both scalar states.
-/

@[expose] public section

variable [spatialPair : LocalizedBoundary.GatePair]

noncomputable section
namespace LocalizedBoundary.Switched
open Set Filter MeasureTheory Spatial Characteristics

variable {Ω Γ : Set Plane} {c : Chart Ω Γ} {X Y : Plane → Plane}
  {A L m S : ℝ}

/-- The paths for one test describe the same geometric stage as the scalar
transport. The identifying equations only concern the physical inlet. -/
structure Fits (u : Test c X Y A L m S) (g : Stage Ω) (d : ℝ) where
  prior : ∀ z : Plane, Path X Y A d 0 z
  enter : ∀ y x : ℝ, Path X Y A d x (c.ξ y)
  inflow : Inlet d
  transit : ∀ z, g.F z = (prior z).finish
  survival : g.K = {z ∈ Ω | (prior z).stays u.depth}
  kept : ∀ y ∈ Ioc (1:ℝ) 2, inflow.K y = u.kept (enter y)
  arrival : ∀ y ∈ Ioc (1:ℝ) 2, ∀ x, inflow.hit (y,x) = (enter y x).finish
  image : g.R = inflow.R
  inverse : g.back = inflow.back

namespace Fits

variable {u : Test c X Y A L m S} {g : Stage Ω} {a f : Plane → ℝ} {d t : ℝ}
  {w w' : Vorticity Ω} (r : Fits u g d)

theorem old_indicator (t : ℝ) {z : Plane} (hz : z ∈ Ω) :
    u.old (r.prior z) t = g.K.indicator (u.p (t+d) ∘ g.F) z := by
  classical
  have h : z ∈ g.K ↔ (r.prior z).stays u.depth := by rw [r.survival]; exact and_iff_right hz
  by_cases he : z ∈ g.K
  · rw [indicator_of_mem he,Function.comp_apply,r.transit,Test.old,ite_eq_left (h.mp he)]
  · rw [indicator_of_notMem he,Test.old,ite_eq_right (mt h.mpr he)]

theorem measured (hΩ : MeasurableSet Ω) (t : ℝ) :
    AEStronglyMeasurable (fun z => u.old (r.prior z) t) (volume.restrict Ω) := by
  have h := (((u.p_regular (t+d)).smooth.continuous.measurable.comp
    g.F.measurable).indicator g.old_meas).aestronglyMeasurable (μ := volume.restrict Ω)
  apply h.congr
  filter_upwards [ae_restrict_mem hΩ] with z hz using (r.old_indicator t hz).symm

omit spatialPair in
theorem slice_compact (hs : HasCompactSupport a) (t : ℝ) :
    HasCompactSupport (fun x => a (t,x)) :=
  HasCompactSupport.of_support_subset_isCompact (hs.isCompact.image continuous_snd)
    (fun x hx => ⟨(t,x),subset_tsupport a (show (t,x) ∈ Function.support a from hx),rfl⟩)

theorem slice_of_compact (ha : Continuous a) (hs : HasCompactSupport a)
    (t : ℝ) (y : ℝ) (hy : y ∈ Ioc (1:ℝ) 2) :
    Integrable (u.newly a t (r.enter y)) := by
  have hsup := slice_compact hs t
  have hcont : Continuous (fun x => a (t,x)) := ha.comp (continuous_const.prodMk continuous_id)
  have hi := (hcont.integrable_of_hasCompactSupport hsup (μ := volume)).const_mul
    (GatePair.f y * inletCurl c y)
  have hm : Measurable (fun x => u.p (t+d) ((r.enter y x).finish)) := by
    simp_rw [← r.arrival y hy]
    exact (u.p_regular _).smooth.continuous.measurable.comp
      (r.inflow.hit_meas.comp (measurable_const.prodMk measurable_id))
  exact hi.bdd_mul (c := L) hm.aestronglyMeasurable
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact u.bound _ _)

/-- Test the outgoing scalar in image coordinates before going back to
old positions or inlet labels. -/
theorem slice (ha : Continuous a) (hs : tsupport a ⊆ Ioo 0 S ×ˢ Ioo (1/2) (3/4))
    (t : ℝ) (y : ℝ) (hy : y ∈ Ioc (1:ℝ) 2) :
    Integrable (u.newly a t (r.enter y)) := by
  exact r.slice_of_compact ha ((isCompact_Icc.prod isCompact_Icc).of_isClosed_subset (isClosed_tsupport a)
      (hs.trans (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self))) t y hy

def tested (u : Test c X Y A L m S) (g : Stage Ω) (d t : ℝ) (a f : Plane → ℝ) (z : Plane) :=
  g.step c a t f z * u.p (t+d) z

theorem prior_pairing (hΩ : MeasurableSet Ω) (hw : ⇑w =ᵐ[volume.restrict Ω] f) (t : ℝ)
    (a : Plane → ℝ) :
    (∫ z in g.old, tested u g d t a f z) = ∫ z in Ω, w z * u.old (r.prior z) t := by
  unfold Stage.old
  rw [g.area.setIntegral_image_emb g.F.measurableEmbedding,
    ← inter_eq_self_of_subset_right g.start, ← setIntegral_indicator g.old_meas]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem hΩ,hw] with z hz he
  rw [r.old_indicator t hz,he]
  by_cases hk : z ∈ g.K
  · rw [indicator_of_mem hk,indicator_of_mem hk,tested,g.on_old c a t f hk]
    rfl
  · rw [indicator_of_notMem hk,indicator_of_notMem hk,mul_zero]

theorem entry_pairing (hd : 0 < d) (hi : IntegrableOn (tested u g d t a f) g.R) :
    IntervalIntegrable (fun y => ∫ x in u.kept (r.enter y), u.newly a t (r.enter y) x)
      volume (1:ℝ) 2 ∧
    (∫ z in g.R, tested u g d t a f z) =
      d * ∫ y in (1:ℝ)..2, ∫ x in u.kept (r.enter y), u.newly a t (r.enter y) x := by
  rw [r.image] at hi ⊢
  obtain ⟨h₁,h₂⟩ := r.inflow.integral hd hi
  have he : EqOn (fun y => ∫ x in r.inflow.K y,
        GatePair.f y * tested u g d t a f (r.inflow.hit (y,x)))
      (fun y => ∫ x in u.kept (r.enter y), u.newly a t (r.enter y) x) (Ioc (1:ℝ) 2) := by
    intro y hy
    dsimp only
    rw [← r.kept y hy]
    apply setIntegral_congr_fun (r.inflow.K_meas y hy)
    intro x hx
    have hz : r.inflow.hit (y,x) ∈ g.R := r.image.symm ▸ r.inflow.inside y hy x hx
    dsimp only [tested,Test.newly]
    rw [g.on_new c a t f hz,r.inverse,r.inflow.inverse y hy x hx,r.arrival y hy x]
    dsimp only [value]
    ring
  have hle : (1:ℝ) ≤ 2 := by norm_num
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hle] at h₁ ⊢
  rw [intervalIntegral.integral_of_le hle] at h₂ ⊢
  exact ⟨h₁.congr_fun he measurableSet_Ioc,
    h₂.trans (congrArg (d * ·) (setIntegral_congr_fun measurableSet_Ioc he))⟩

theorem cell_of_compact [IsFiniteMeasure (volume.restrict Ω)]
    (r : Fits u g d) (hΩ : MeasurableSet Ω) (hd : 0 < d)
    (ha : Continuous a) (hs : HasCompactSupport a)
    (hw : ⇑w =ᵐ[volume.restrict Ω] f)
    (hw' : ⇑w' =ᵐ[volume.restrict Ω] g.step c a t f) : Nonempty (Cell u a d t w w') := by
  have he : (fun z => w' z * u.p (t+d) z) =ᵐ[volume.restrict Ω] tested u g d t a f :=
    hw'.mul EventuallyEq.rfl
  have hi : IntegrableOn (tested u g d t a f) Ω :=
    (((Lp.memLp w').integrable (by norm_num)).mul_bdd (c := L)
      (u.p_regular (t+d)).smooth.continuous.aestronglyMeasurable
      (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact u.bound _ _)).congr he
  have hnew := hi.mono_set g.fresh
  obtain ⟨hin,hentry⟩ := r.entry_pairing hd hnew
  refine ⟨⟨r.prior,r.enter,fun y hy => r.kept y hy ▸ r.inflow.K_meas y hy,
    r.measured hΩ t,r.slice_of_compact ha hs t,hin,?_⟩⟩
  have hsub : g.old ∪ g.R ⊆ Ω := union_subset g.finish g.fresh
  have hzero : ∀ z ∉ g.old ∪ g.R, tested u g d t a f z = 0 := by
    intro z hz
    obtain ⟨h₁,h₂⟩ := not_or.mp hz
    simp [tested,Stage.step,indicator_of_notMem h₁,indicator_of_notMem h₂]
  rw [integral_congr_ae he,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume.restrict Ω) hzero,
    Measure.restrict_restrict_of_subset hsub,
    setIntegral_union (s := g.old) g.separate g.new_meas (hi.mono_set g.finish) hnew,
    hentry,r.prior_pairing hΩ hw t a]

theorem cell [IsFiniteMeasure (volume.restrict Ω)]
    (r : Fits u g d) (hΩ : MeasurableSet Ω) (hd : 0 < d)
    (ha : Continuous a) (hs : tsupport a ⊆ Ioo 0 S ×ˢ Ioo (1/2) (3/4))
    (hw : ⇑w =ᵐ[volume.restrict Ω] f)
    (hw' : ⇑w' =ᵐ[volume.restrict Ω] g.step c a t f) : Nonempty (Cell u a d t w w') := by
  exact r.cell_of_compact hΩ hd ha ((isCompact_Icc.prod isCompact_Icc).of_isClosed_subset (isClosed_tsupport a)
      (hs.trans (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self))) hw hw'

end Fits
end LocalizedBoundary.Switched
