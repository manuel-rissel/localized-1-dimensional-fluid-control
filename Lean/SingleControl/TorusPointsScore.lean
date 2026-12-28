module
public import SingleControl.TorusPointsPole

/-! # Pairing simultaneous periodic observations with localized sources -/
@[expose] public noncomputable section
namespace SingleControl.TorusPoints
open Set Filter MeasureTheory FlowAnalysis
open Periodization PeriodicVortices PuncturedLattice LocalTorusForcing
open GreenPotentialAnalytic PeriodicLogarithmicPotential GreenHessianSingularity
open scoped Topology ContDiff
local notation "ℙ" => ℝ × ℝ
variable {ι : Type} [Fintype ι] {x e : ι → ℙ} {O : Set ℙ}

open GreenKernelDetection GreenLerayKernel GreenLerayProjection
open GreenLogarithm (dot)
open ZeroMeanTests

def load (f : ℙ → ℝ) (d y : ℙ) := f y • d

theorem load_sub (f : ℙ → ℝ) (d : ℙ) : tsupport (load f d) ⊆ tsupport f :=
  tsupport_smul_subset_left _ _

theorem score (hs : O ⊆ (removed x)ᶜ) {f : ℙ → ℝ} (hf : IsTest O f)
    (d : ℙ) (e : ι → ℙ) :
    (∑ i, dot (e i) (projectedField (load f d) (x i))) =
      -(2 * Real.pi)⁻¹ * ∫ y, f y * dot d (kernel x e y) := by
  let g := load f d
  have hg : ContDiff ℝ ∞ g := hf.1.smul contDiff_const
  have hc : HasCompactSupport g := hf.2.1.smul_right
  have ha (i : ι) (y) (hy : y ∈ tsupport g) : x i - y ∈ offPoles 1 0 :=
    (avoid _).mp (hs (hf.2.2 (load_sub f d hy))) i
  let I := fun i y => dot (e i) (hessianColumn potential (x i - y) (g y))
  have hi (i) : Integrable (I i) :=
    hessian_pairing_integrable g hg hc (x i) (ha i) (e i)
  have hp (i y) : I i y = f y * dot d (hessianColumn potential (x i - y) (e i)) := by
    by_cases h : y ∈ tsupport f
    · exact dot_hessianColumn_smul (potential_contDiffAt_of_offPoles
        ((avoid _).mp (hs (hf.2.2 h)) i)) _ d _
    simp [I,g,load,image_eq_zero_of_notMem_tsupport h,hessianColumn_zero,dot]
  have hh (i) : dot (e i) (projectedField g (x i)) =
      -(2 * Real.pi)⁻¹ * ∫ y, I i y :=
    dot_projectedField_eq_kernel_integral g hg hc (x i) (e i) (ha i)
  change (∑ i, dot (e i) (projectedField g (x i))) = _
  simp_rw [hh]
  rw [← Finset.mul_sum,← integral_finsetSum _ (fun i _ => hi i)]
  apply congrArg (-(2 * Real.pi)⁻¹ * ·)
  apply integral_congr_ae
  filter_upwards with y
  simp_rw [hp]
  rw [← Finset.mul_sum]
  apply congrArg (f y * ·)
  let A := d.1 • ContinuousLinearMap.fst ℝ ℝ ℝ + d.2 • ContinuousLinearMap.snd ℝ ℝ ℝ
  exact (map_sum A (fun i => hessianColumn potential (x i - y) (e i)) Finset.univ).symm

end SingleControl.TorusPoints

