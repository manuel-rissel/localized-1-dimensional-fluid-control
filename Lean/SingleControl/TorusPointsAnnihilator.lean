module
public import SingleControl.TorusPointsScore
public import FlowAnalysis.Separation

/-! # Finite point interpolation by projected zero-mean profiles -/
@[expose] public noncomputable section
namespace SingleControl.TorusPoints
open Set Filter MeasureTheory FlowAnalysis
open Periodization PeriodicVortices PuncturedLattice LocalTorusForcing
open GreenPotentialAnalytic PeriodicLogarithmicPotential GreenHessianSingularity
open scoped Topology ContDiff
local notation "ℙ" => ℝ × ℝ
variable {ι : Type} [Fintype ι] {x e : ι → ℙ} {O : Set ℙ}

open ZeroMeanTests GreenLerayProjection
open GreenLogarithm (dot)

theorem annihilator (ho : IsOpen O) (hn : O.Nonempty) (hs : O ⊆ (removed x)ᶜ)
    (hx : Function.Injective (toTorus ∘ x))
    (hz : ∀ f, IsTest O f → (∫ y, f y) = 0 → ∀ d,
      (∑ i, dot (e i) (projectedField (load f d) (x i))) = 0) (i : ι) :
    e i = 0 := by
  have h (d) (f) (hf : IsTest O f) (hf' : (∫ y, f y) = 0) :
      (∫ y, f y * dot d (kernel x e y)) = 0 := by
    have hh := hz f hf hf' d
    rw [score hs hf] at hh
    exact (mul_eq_zero.mp hh).resolve_left (neg_ne_zero.mpr
      (inv_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero)))
  obtain ⟨a,ha⟩ := analytic_constant_of_zero_mean_annihilator ho hn hs (connected x)
    (K := fun y => (kernel x e y).1)
    (fun y hy => analyticAt_fst.comp (analytic x e y hy))
    (by simpa [dot] using h (1,0))
  obtain ⟨b,hb⟩ := analytic_constant_of_zero_mean_annihilator ho hn hs (connected x)
    (K := fun y => (kernel x e y).2)
    (fun y hy => analyticAt_snd.comp (analytic x e y hy))
    (by simpa [dot] using h (0,1))
  exact rigid (C := (a,b)) hx (fun y hy => Prod.ext (ha y hy) (hb y hy)) i

theorem dual (L : (ι → ℙ) →L[ℝ] ℝ) : ∃ e : ι → ℙ, ∀ y, L y = ∑ i, dot (e i) (y i) := by
  classical
  let A (i : ι) := L.toLinearMap.comp (LinearMap.single ℝ (fun _ : ι => ℙ) i)
  refine ⟨fun i => (A i (1,0),A i (0,1)),fun y => ?_⟩
  have hs : y = ∑ i, Pi.single i (y i) := by
    funext i
    rw [Finset.sum_apply,Fintype.sum_pi_single]
  conv_lhs => rw [hs,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change A i (y i) = _
  have hv (z : ℙ) : z = z.1 • ((1,0) : ℙ) + z.2 • ((0,1) : ℙ) := by
    ext <;> simp
  conv_lhs => rw [hv (y i),map_add,map_smul,map_smul]
  simp [dot,mul_comm]

end SingleControl.TorusPoints

