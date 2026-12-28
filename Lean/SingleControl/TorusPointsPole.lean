module
public import SingleControl.TorusPointsDomain

/-! # Separating the pole of a single observation in a finite sum -/
@[expose] public noncomputable section
namespace SingleControl.TorusPoints
open Set Filter MeasureTheory FlowAnalysis
open Periodization PeriodicVortices PuncturedLattice LocalTorusForcing
open GreenPotentialAnalytic PeriodicLogarithmicPotential GreenHessianSingularity
open scoped Topology ContDiff
local notation "ℙ" => ℝ × ℝ
variable {ι : Type} [Fintype ι] {x e : ι → ℙ} {O : Set ℙ}

theorem near (hx : Function.Injective (toTorus ∘ x)) (i : ι) :
    ∀ᶠ p in 𝓝[≠] (0 : ℙ), x i - p ∈ (removed x)ᶜ := by
  simp only [avoid, eventually_all]
  intro j
  by_cases h : j = i
  · subst j
    simp only [sub_sub_cancel]
    exact punctured_nhds_mem_offPoles one_pos 0
  have ha : ContinuousAt (fun p => x j - (x i-p)) (0 : ℙ) := by fun_prop
  apply (ha.eventually (p := fun y => y ∈ offPoles 1 0) ?_).filter_mono nhdsWithin_le_nhds
  exact (offPoles_isOpen one_ne_zero 0).mem_nhds (by simpa using different hx h)

theorem rigid (hx : Function.Injective (toTorus ∘ x)) {C : ℙ}
    (h : ∀ y ∈ (removed x)ᶜ, kernel x e y = C) (i : ι) : e i = 0 := by
  classical
  by_contra he
  let R := fun p : ℙ => hessianColumn correction p (e i) +
    ∑ j ∈ Finset.univ.erase i, hessianColumn potential (x j - (x i-p)) (e j)
  have hr : ContDiffAt ℝ 2 correction (0 : ℙ) :=
    (contDiff_infty.mp correction_contDiff 2).contDiffAt
  have hc : ContinuousAt R (0 : ℙ) := by
    apply (hessianColumn_continuousAt hr (e i)).add
    apply tendsto_finsetSum
    intro j hj
    have ha : ContinuousAt (fun p => x j - (x i-p)) (0 : ℙ) := by fun_prop
    have hd : x j - (x i - 0) ∈ offPoles 1 0 := by
      simpa using different hx (Finset.mem_erase.mp hj).1
    exact (potential_hessian_analytic (e j) _ hd).continuousAt.comp (f := fun p => x j - (x i-p)) ha
  have hm := hessianColumn_eventually_log_model (G := potential) (a := 1) (r := 1/8)
    (by norm_num) hr (fun p hp _ => by simpa only [one_smul] using potential_log_expansion hp) (e i)
  apply GreenLogarithm.not_constant_with_continuous_remainder he one_ne_zero hc
  refine ⟨C,?_⟩
  filter_upwards [hm,near hx i] with p hp hy
  rw [← h _ hy,kernel,← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    sub_sub_cancel,hp,add_assoc]

end SingleControl.TorusPoints

