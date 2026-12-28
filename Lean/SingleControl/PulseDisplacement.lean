module

public import SingleControl.PulseMotion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weak displacement estimate for the old vorticity
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Cartesian.Motion
open Set Real Filter Topology MeasureTheory
open LocalizedBoundary LocalizedBoundary.Spatial
open scoped InnerProductSpace

variable {h L δ C : ℝ} {q : Plane → ℝ} {A E Ω S D : Set Plane} {F : Plane → Plane}
  {z w : Scalar Ω} {f : Frame L}

def Thin (Ω S : Set Plane) (h : ℝ) :=
  ∀ x ∈ Ω \ S, Metric.infDist x (frontier Ω) ≤ h

lemma thin_subset (T : Tube f A E δ) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ h : ℝ in 𝓝[>] 0, B*h ∈ Ioc 0 δ ∧
    ∀ S, Thin (interior A) S h → interior A \ S ⊆ f.map '' strip L (B*h) := by
  obtain ⟨c,hc,hc₁,hc₂⟩ := T.wallDist_lower
  have hc₀ : 0 < c := by linarith
  have ht : Tendsto (fun h : ℝ => 2*c*h) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_id (x := 𝓝 (0:ℝ))).const_mul (2*c)).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
  refine ⟨2*c,by positivity,?_⟩
  filter_upwards [ht.eventually (gt_mem_nhds T.depth),self_mem_nhdsWithin] with h hh hp
  change 0 < h at hp
  refine ⟨⟨by positivity,hh.le⟩,?_⟩
  intro S hs x hx
  have he : wallDist A δ x ≤ h := by
    have hdata := hs x hx
    rw [T.wall_interior] at hdata
    exact (min_le_right _ _).trans hdata
  have hb : c*wallDist A δ x < 2*c*h :=
    (mul_le_mul_of_nonneg_left he hc₀.le).trans_lt (by nlinarith)
  have hi := hx.1
  rw [T.part] at hi
  rcases hi with ⟨⟨s,d⟩,⟨hs',hd⟩,rfl⟩ | he'
  · exact ⟨(s,d),⟨hs',hd.1,(hc₁ s d (Ioo_subset_Icc_self hd)).trans_lt hb⟩,rfl⟩
  · exact False.elim ((hc₂ _ he').not_gt (hb.trans hh))

theorem test_displacement (T : Tube f A E δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ S D F, Step (interior A) S D F h →
      Thin (interior A) S h → ∀ q : Plane → ℝ, ∀ hq : ContDiff ℝ (⊤ : ℕ∞) q,
      ∀ k : HasCompactSupport q, tsupport q ⊆ interior A →
      (∫ x in interior A, testShift S F q x ^ 2) ≤ C*h^2*‖gradTest (interior A) q hq k‖^2 := by
  obtain ⟨B,_,hb⟩ := thin_subset T
  obtain ⟨M,hM,hm⟩ := strip_estimate T
  refine ⟨136+M*B^2,by positivity,?_⟩
  filter_upwards [hb,self_mem_nhdsWithin] with h hh hp
  intro S D F p hs q hq k hsub
  have hmem : MemLp q 2 (volume.restrict (interior A)) := hq.continuous.memLp_of_hasCompactSupport k
  have hi := (memLp_two_iff_integrable_sq (p.test_mem hmem).aestronglyMeasurable).mp (p.test_mem hmem)
  have hs' := survivors T.compact hp hq k hsub p.measurable
    (p.survivors.trans interior_subset) (p.target.trans interior_subset) p.area p.small
  have hu : (∫ x in S, testShift S F q x ^ 2) ≤ 136*h^2*‖gradTest (interior A) q hq k‖^2 := by
    refine le_trans (le_of_eq (setIntegral_congr_fun p.measurable ?_)) hs'
    intro x hx
    simp [testShift,hx]
  have hv : (∫ x in interior A \ S, testShift S F q x ^ 2) ≤
      M*(B*h)^2*‖gradTest (interior A) q hq k‖^2 := by
    have hj : Integrable (fun x => q x^2) :=
      (memLp_two_iff_integrable_sq hq.continuous.aestronglyMeasurable).mp
        (hq.continuous.memLp_of_hasCompactSupport k)
    have hj' := hj.integrableOn (s := f.map '' strip L (B*h))
    have hthin := hh.2 S hs
    refine le_trans (le_of_eq (setIntegral_congr_fun
      (isOpen_interior.measurableSet.diff p.measurable) ?_))
      ((setIntegral_mono_set hj' (Eventually.of_forall fun _ => sq_nonneg _)
        (Eventually.of_forall fun _ => @hthin _)).trans (hm _ hh.1 q hq k hsub))
    intro x hx
    simp [testShift,hx.2]
  rw [setIntegral_sdiff p.measurable hi p.survivors] at hv
  linarith

lemma Step.dual_estimate (p : Step Ω S D F h) (m : Moves S D F z w)
    (hh : 0 < h) (hC : 0 ≤ C)
    (he : ∀ q : Plane → ℝ, ∀ hq : ContDiff ℝ (⊤ : ℕ∞) q,
      ∀ k : HasCompactSupport q, tsupport q ⊆ Ω →
      (∫ x in Ω, testShift S F q x ^ 2) ≤ C*h^2*‖gradTest Ω q hq k‖^2)
    (v : TestSpace Ω) :
    |⟪v.val,w-z⟫_ℝ| ≤ √C*h*‖testGrad Ω v‖*‖z‖ := by
  let q := representative Ω v
  obtain ⟨hq,k,hs,hr⟩ := representative_represents v
  have hm : MemLp q 2 (volume.restrict Ω) := (Lp.memLp v.val).ae_eq hr.symm
  let R := testShift S F q
  have hR := p.test_mem hm
  rw [p.dual m hr,← Real.norm_eq_abs]
  have hi : IntegrableOn (fun x => |R x| * |z x|) Ω :=
    hR.abs.integrable_mul (Lp.memLp z).abs
  refine (norm_integral_le_of_norm_le hi ?_).trans ((cauchy_abs hR (Lp.memLp z)).trans ?_)
  · filter_upwards with x
    rw [Real.norm_eq_abs,abs_mul]
  · rw [← Lp.norm_sq_eq_integral_sq,sqrt_sq (norm_nonneg _)]
    refine mul_le_mul_of_nonneg_right ((sqrt_le_sqrt (he q hq k hs)).trans_eq ?_) (norm_nonneg _)
    rw [sqrt_mul (by positivity),sqrt_mul hC,sqrt_sq hh.le,sqrt_sq (norm_nonneg _)]
    rfl

end SingleControl.Pulse.Cartesian.Motion
