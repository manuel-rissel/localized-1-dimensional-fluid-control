module
public import FlowAnalysis.LocalizedProjectedSpanning
public import FlowAnalysis.PuncturedTorus

/-! # The common domain of a finite family of periodic Green kernels -/
@[expose] public noncomputable section
namespace SingleControl.TorusPoints
open Set Filter MeasureTheory FlowAnalysis
open Periodization PeriodicVortices PuncturedLattice LocalTorusForcing
open GreenPotentialAnalytic PeriodicLogarithmicPotential GreenHessianSingularity
open scoped Topology ContDiff
local notation "ℙ" => ℝ × ℝ
variable {ι : Type} [Fintype ι] {x e : ι → ℙ} {O : Set ℙ}

def removed (x : ι → ℙ) := ⋃ i, (fun y => x i - y) ⁻¹' poles 1 0

theorem countable (x : ι → ℙ) : (removed x).Countable :=
  Set.countable_iUnion fun i => (poles_countable 1 0).preimage (Homeomorph.subLeft (x i)).injective

theorem opened (x : ι → ℙ) : IsOpen (removed x)ᶜ :=
  (isClosed_iUnion_of_finite fun _i =>
    (poles_isClosed one_ne_zero 0).preimage (continuous_const.sub continuous_id)).isOpen_compl

theorem connected (x : ι → ℙ) : IsPreconnected (removed x)ᶜ :=
  ((countable x).isPathConnected_compl_of_one_lt_rank plane_rank_gt_one).isConnected.isPreconnected

omit [Fintype ι] in
theorem avoid (x : ι → ℙ) {y : ℙ} :
    y ∈ (removed x)ᶜ ↔ ∀ i, x i - y ∈ offPoles 1 0 := by
  simp [removed,offPoles]

omit [Fintype ι] in
theorem different (hx : Function.Injective (toTorus ∘ x)) {i j : ι} (hn : j ≠ i) :
    x j - x i ∈ offPoles 1 0 := by
  rintro ⟨k,hk⟩
  change 0 + shift 1 k = x j - x i at hk
  rw [zero_add,eq_sub_iff_add_eq] at hk
  apply hn
  apply hx
  exact (PuncturedTorus.toTorus_eq_iff_mem_poles (x j) (x i)).mpr ⟨k,(add_comm _ _).trans hk⟩

def kernel (x e : ι → ℙ) (y : ℙ) := ∑ i, hessianColumn potential (x i - y) (e i)

theorem analytic (x e : ι → ℙ) : AnalyticOnNhd ℝ (kernel x e) (removed x)ᶜ := by
  intro y hy
  refine Finset.analyticAt_fun_sum _ (fun i _ => ?_)
  exact (potential_hessian_analytic (e i) _ ((avoid _).mp hy i)).comp
    (analyticAt_const.sub analyticAt_id)

end SingleControl.TorusPoints

