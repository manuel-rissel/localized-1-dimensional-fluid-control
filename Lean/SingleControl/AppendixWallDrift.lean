module
public import SingleControl.AppendixWallTime

/-! # Operator continuity of general smooth harmonic drifts -/

@[expose] public noncomputable section
namespace SingleControl.AppendixWall
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff Topology InnerProductSpace

open SingleControl.Pulse SingleControl.Pulse.Cartesian
open SingleControl.Cone.Rough SingleControl.Pulse.Cartesian.SlotEnergy
open Planar.FreeControl (Trace)

open SingleControl.JointWall (Drift transport_delta)

variable {Ω Γ : Set Plane} {K : Type} [TopologicalSpace K] {R d T N : ℝ}
  {A : K → ℝ → ℝ} {Y : H Ω}

theorem drift_continuous (hR : 0 ≤ R) (hy : ∀ᵐ x ∂volume.restrict Ω, ‖Y x‖ ≤ R)
    (hA : Continuous (fun i : K × ℝ => A i.1 i.2))
    {B : K → Drift Ω d} {L : K → ℝ → Scalar Ω →L[ℝ] H Ω}
    (hL : ∀ k, Multiplies d (fun t => A k t • Y) (L k))
    (hB : ∀ k, Transported (B k) (L k)) : Continuous B := by
  let F : C(K × Icc 0 d,ℝ) := ⟨fun i => A i.1 i.2.val,
    hA.comp (continuous_fst.prodMk continuous_snd.subtype_val)⟩
  apply continuous_iff_continuousAt.mpr
  intro p
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have ht := tendsto_iff_norm_sub_tendsto_zero.mp (F.curry.continuous.tendsto p)
  have ht' : Tendsto (fun q =>
      ‖curl Ω‖ * (‖F.curry q - F.curry p‖ * R) * ‖val Ω‖) (𝓝 p) (𝓝 0) := by
    simpa using ((ht.mul_const R).const_mul ‖curl Ω‖).mul_const ‖val Ω‖
  exact squeeze_zero (fun _ => norm_nonneg _) (fun q =>
    transport_delta (hL q) (hL p) (hB q) (hB p) hR hy (norm_nonneg _)
      (fun t ht => (F.curry q - F.curry p).norm_coe_le_norm ⟨t,ht⟩)) ht'

private theorem operators {E : Set Plane} {Y : H (interior E)}
    (dom : Domain (interior E) Γ) (hp : 0 ≤ N) (hy : ∀ᵐ x ∂volume.restrict (interior E), ‖Y x‖ ≤ N)
    (hA : Continuous (fun i : K × ℝ => A i.1 i.2))
    (hv : ∀ k, Velocity d N (fun t => A k t • Y)) :
    ∃ B : K → Drift (interior E) d, Continuous B ∧ ∀ k,
      Cone.Rough.Bounded (B k) (N*‖curl (interior E)‖) ∧ DriftLoad (fun t => A k t • Y) (B k) := by
  let H := fun k => (hv k).transport hp dom.isOpen
  let D := fun k => (H k).choose
  let B := fun k => (H k).choose_spec.choose
  have hd (k) : Multiplies d (fun t => A k t • Y) (D k) := (H k).choose_spec.choose_spec.1
  have hb (k) : Transported (B k) (D k) := (H k).choose_spec.choose_spec.2.1
  refine ⟨B,drift_continuous (L := D) hp hy hA hd hb,fun k => ?_⟩
  exact ⟨(H k).choose_spec.choose_spec.2.2,Cone.Passive.drift_load (hd k) (hb k)⟩

private theorem velocity_family [CompactSpace K] (hR : 0 ≤ R)
    (hy : ∀ᵐ x ∂volume.restrict Ω, ‖Y x‖ ≤ R) (hA : Continuous (fun i : K × ℝ => A i.1 i.2)) (d : ℝ) :
    ∃ N ≥ 0, (∀ᵐ x ∂volume.restrict Ω, ‖Y x‖ ≤ N) ∧ (∀ k, Velocity d N (fun t => A k t • Y)) := by
  obtain ⟨L,hL⟩ := (isCompact_univ.prod (isCompact_Icc (a := 0) (b := d))).exists_bound_of_continuousOn
    hA.continuousOn
  let N := max L 1 * R
  have hn : R ≤ N := le_mul_of_one_le_left hR (le_max_right _ _)
  have hp := hR.trans hn
  have hv (k : K) : Velocity d N (fun t => A k t • Y) := by
    have hc : Continuous (A k) := hA.comp (continuous_const.prodMk continuous_id)
    refine ⟨(hc.smul continuous_const).aestronglyMeasurable,?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    filter_upwards [hy,Lp.coeFn_smul (A k t) Y] with x hx hx'
    rw [hx',Pi.smul_apply,norm_smul]
    exact mul_le_mul ((hL (k,t) ⟨mem_univ _,ht⟩).trans (le_max_left _ _))
      hx (norm_nonneg _) (zero_le_one.trans (le_max_right _ _))
  have hd := hy.mono (fun _ he => he.trans hn)
  exact ⟨N,hp,hd,hv⟩

theorem drift [CompactSpace K] {E : Set Plane} {Y : H (interior E)} (dom : Domain (interior E) Γ) (hR : 0 ≤ R)
    (hy : ∀ᵐ x ∂volume.restrict (interior E), ‖Y x‖ ≤ R) (hA : Continuous (fun i : K × ℝ => A i.1 i.2)) (d : ℝ) :
    ∃ N ≥ 0, (∀ᵐ x ∂volume.restrict (interior E), ‖Y x‖ ≤ N) ∧
    (∀ k, Velocity d N (fun t => A k t • Y)) ∧
    ∃ B : K → Drift (interior E) d, Continuous B ∧ ∀ k,
      Cone.Rough.Bounded (B k) (N*‖curl (interior E)‖) ∧ DriftLoad (fun t => A k t • Y) (B k) := by
  refine (velocity_family hR hy hA d).elim ?_
  intro N hn
  exact ⟨N,hn.1,hn.2.1,hn.2.2,operators dom hn.1 hn.2.1 hA hn.2.2⟩

end SingleControl.AppendixWall
