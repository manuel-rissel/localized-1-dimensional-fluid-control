module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.Linearised.Torus.Path
public import Planar.Linearised.Pullback
public import FlowAnalysis.PeriodicFlowTorusMeasure
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! # Descending a two-time motion to the physical torus

We transport a compact partition of unity by the inverse motion. The
translated weights still sum to one by lattice equivariance. Unfolding
against these two weights reduces invariance of normalized quotient Haar
measure to planar area preservation.
-/

@[expose] public noncomputable section
namespace Planar.Linearised.Periodic

open MeasureTheory FlowAnalysis ControlFoundations.Registry
open Periodization (shift periodize Lattice)
open PeriodicSourceLift (partitionWeight partitionWeight_contDiff
  partitionWeight_hasCompactSupport periodize_partitionWeight)

set_option maxHeartbeats 750000

private theorem physical_integral (g : Torus → ℝ) (hg : Continuous g)
    (w : Plane → ℝ) (hw : Continuous w) (hc : HasCompactSupport w)
    (hp : ∀ x, periodize period w x = 1) :
    (∫ q, g q ∂haar) =
      |(period ^ Module.finrank ℝ Plane)⁻¹| • ∫ x, g (toTorus x) * w x := by
  have hwp (x : Plane) : periodize 1 (fun y => w (period • y)) x = 1 := by
    unfold periodize
    simp_rw [smul_add, PeriodGeometry.smul_shift]
    exact hp _
  have hwc : HasCompactSupport (fun y : Plane => w (period • y)) :=
    hc.comp_homeomorph (Homeomorph.smul (Units.mk0 period period_pos.ne'))
  change (∫ q, g q ∂PeriodFourier.haar period_pos) = _
  have hj := PeriodicFlowTorusMeasure.integral_eq_weighted_plane
    (fun q => g (PeriodGeometry.torusScale period_pos q))
    (hg.comp (PeriodGeometry.torusScale period_pos).continuous)
    (fun y => w (period • y)) (hw.comp (continuous_const_smul period)) hwc hwp
  refine (PeriodFourier.integral_scale period_pos g).symm.trans (hj.trans ?_)
  have hs := Measure.integral_comp_smul (volume : Measure Plane)
    (fun x => g (toTorus x) * w x) period
  simp only [PeriodGeometry.torusScale_toTorus]
  exact hs

/-- The projection of an equivariant area-preserving planar homeomorphism
preserves normalized physical Haar measure. -/
theorem area_under_quotient (f : Plane ≃ₜ Plane)
    (he : ∀ x n, f.symm (x + shift period n) = f.symm x + shift period n)
    (ha : MeasurePreserving f volume volume) (φ : C(Torus, Torus))
    (hl : ∀ x, φ (toTorus x) = toTorus (f x)) :
    MeasurePreserving φ haar haar := by
  let w : Plane → ℝ := fun x => partitionWeight (period⁻¹ • x)
  have hw : Continuous w :=
    partitionWeight_contDiff.continuous.comp (continuous_const_smul period⁻¹)
  have hc : HasCompactSupport w :=
    partitionWeight_hasCompactSupport.comp_homeomorph
      (Homeomorph.smul (Units.mk0 period⁻¹ (inv_ne_zero period_pos.ne')))
  have hp (x : Plane) : periodize period w x = 1 := by
    unfold periodize w
    simp_rw [smul_add, PeriodGeometry.inv_smul_shift period_pos]
    exact periodize_partitionWeight _
  have hp' (x : Plane) : periodize period (w ∘ f.symm) x = 1 := by
    simp only [periodize, Function.comp_apply, he]
    exact hp _
  refine ⟨φ.continuous.measurable, ?_⟩
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro g
  rw [integral_map φ.continuous.measurable.aemeasurable g.continuous.aestronglyMeasurable,
    physical_integral (fun q => g (φ q)) (g.continuous.comp φ.continuous) w hw hc hp,
    physical_integral _ g.continuous _ (hw.comp f.symm.continuous)
      (hc.comp_homeomorph f.symm) hp']
  congr 1
  simpa only [hl, Function.comp_apply, Homeomorph.symm_apply_apply] using
    ha.integral_comp f.measurableEmbedding (fun x => g (toTorus x) * w (f.symm x))

/-- Representatives of one physical torus point differ by a lattice vector. -/
theorem lift_congr {x y : Plane} (h : toTorus x = toTorus y) :
    ∃ n : Lattice, x = y + shift period n := by
  have he := congrArg (PeriodGeometry.torusScale period_pos).symm h
  change (PeriodGeometry.torusScale period_pos).symm (PeriodGeometry.toTorus period x) =
    (PeriodGeometry.torusScale period_pos).symm (PeriodGeometry.toTorus period y) at he
  rw [PeriodGeometry.torusScale_symm_toTorus, PeriodGeometry.torusScale_symm_toTorus] at he
  obtain ⟨n, hn⟩ := (PuncturedTorus.toTorus_eq_iff_mem_poles _ _).mp he
  refine ⟨n, ?_⟩
  have hs := congrArg (fun z : Plane => period • z) hn
  simpa only [smul_add, smul_inv_smul₀ period_pos.ne', PeriodGeometry.smul_shift] using hs.symm

theorem physical_quotient : IsOpenQuotientMap toTorus := by
  have hq : IsOpenQuotientMap
      (Prod.map ((↑) : ℝ → AddCircle period) ((↑) : ℝ → AddCircle period)) :=
    (QuotientAddGroup.isOpenQuotientMap_mk (N := AddSubgroup.zmultiples period)).prodMap
      (QuotientAddGroup.isOpenQuotientMap_mk (N := AddSubgroup.zmultiples period))
  exact Homeomorph.finTwoArrow.symm.isOpenQuotientMap.comp hq

/-- Descent commutes with continuous variation of arbitrary parameters. -/
theorem descend_family {X : Type*} [TopologicalSpace X] (M : X → Plane → Plane)
    (hj : Continuous (fun p : X × Plane => M p.1 p.2))
    (he : ∀ t x n, M t (x + shift period n) = M t x + shift period n) :
    ∃ A : C(X, C(Torus, Torus)), ∀ t x, A t (toTorus x) = toTorus (M t x) := by
  let φ (t : X) (q : Torus) := toTorus (M t (representative q))
  have hl (t : X) (x : Plane) : φ t (toTorus x) = toTorus (M t x) := by
    have hr : toTorus (representative (toTorus x)) = toTorus x := by
      funext i
      fin_cases i <;> exact Quotient.out_eq _
    obtain ⟨n, hn⟩ := lift_congr hr
    unfold φ
    rw [hn, he]
    exact PeriodGeometry.toTorus_shift period _ n
  have hj' : Continuous (fun p : X × Torus => φ p.1 p.2) := by
    have hq : IsOpenQuotientMap (Prod.map (id : X → X) toTorus) :=
      (Homeomorph.refl _).isOpenQuotientMap.prodMap physical_quotient
    apply hq.continuous_comp_iff.mp
    change Continuous (fun p : X × Plane => φ p.1 (toTorus p.2))
    simp_rw [hl]
    exact (PeriodGeometry.toTorus_continuous period).comp hj
  exact ⟨(⟨_, hj'⟩ : C(X × Torus, Torus)).curry, hl⟩

/-- Descend a two-time area-preserving planar motion that commutes with
all translations of the physical period lattice. -/
theorem descend {S : ℝ} (hS : 0 ≤ S) (M : Time S → Time S → Plane → Plane)
    (hj : Continuous (fun p : (Time S × Time S) × Plane => M p.1.1 p.1.2 p.2))
    (he : ∀ t s x n, M t s (x + shift period n) = M t s x + shift period n)
    (hi : ∀ t x, M t t x = x)
    (hc : ∀ t r s x, M t r (M r s x) = M t s x)
    (ha : ∀ t s, MeasurePreserving (M t s) volume volume) :
    ∃ F : Flow S haar, ∀ t s x, F.Φ t s (toTorus x) = toTorus (M t s x) := by
  obtain ⟨A, hA⟩ := descend_family (fun p : Time S × Time S => M p.1 p.2)
    hj (fun p => he p.1 p.2)
  have hl (t s : Time S) (x : Plane) : A (t,s) (toTorus x) = toTorus (M t s x) :=
    hA (t,s) x
  refine ⟨⟨hS, fun t s => A (t,s), A.continuous, ?_, ?_, ?_⟩, hl⟩
  · intro t s
    let f : Plane ≃ₜ Plane := {
      toFun := M t s
      invFun := M s t
      left_inv := fun x => (hc s t s x).trans (hi s x)
      right_inv := fun x => (hc t s t x).trans (hi t x)
      continuous_toFun := hj.comp ((continuous_const (y := (t,s))).prodMk continuous_id)
      continuous_invFun := hj.comp ((continuous_const (y := (s,t))).prodMk continuous_id) }
    exact area_under_quotient f (he s t) (ha t s) (A (t,s)) (hl t s)
  · intro t q
    obtain ⟨x, rfl⟩ := PeriodGeometry.toTorus_surjective period q
    change A (t,t) (toTorus x) = toTorus x
    rw [hl, hi]
  · intro t r s q
    obtain ⟨x, rfl⟩ := PeriodGeometry.toTorus_surjective period q
    change A (t,r) (A (r,s) (toTorus x)) = A (t,s) (toTorus x)
    rw [hl, hl, hl, hc]

end Planar.Linearised.Periodic
