module

public import Planar.ArcProof.Densities

/-!
# The two physical Green identities

In the auxiliary wall chart, the inlet and outlet have unit label
length. The identities below remove the gap and both end margins, and
put the two Jacobians back into the original arclength integrals.
-/

@[expose] public noncomputable section
namespace Planar.ArcControl.Densities
open Set MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff
variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} (p : Densities c)
  {d : Chart Ω (frontier Ω)} (hd : c.Aligned d)

include hd

set_option maxHeartbeats 1000000 in
theorem normal_integral (a b : ℝ) {ψ : Plane → ℝ} (hψ : Continuous ψ) :
    (∫ y in Ioo (0:ℝ) 5, ψ (d.ξ y) *
      (a • @GatePair.P₁ p.gates y + b • @GatePair.P₂ p.gates y).1) =
    ∫ z in region c, ψ (c.ξ z) *
      (a * Wall.q₀ p.u p.v z + b * Wall.q₁ c.L p.u p.v z) := by
  let pair : GatePair := p.gates
  let A (z : ℝ) := ψ (c.ξ z) * (-a - b * Wall.label c.L z)
  let B (z : ℝ) := ψ (c.ξ z) * (a + b * Wall.average c.L p.u)
  have hA : Continuous A := (hψ.comp c.smooth.continuous).mul
    (continuous_const.sub (continuous_const.mul
      (continuous_const.add (continuous_id.div_const _))))
  have hB : Continuous B := (hψ.comp c.smooth.continuous).mul continuous_const
  refine Eq.trans ?_ ((p.integral_pair A B hA hB).trans ?_)
  · apply setIntegral_congr_fun measurableSet_Ioo
    intro y _
    dsimp only [GatePair.P₁,GatePair.P₂,Prod.smul_fst,Prod.fst_add,smul_eq_mul,A,B]
    have he : GatePair.second.q y = GatePair.meanLabel * GatePair.g y - y * GatePair.f y := rfl
    rw [c.label_inlet,he,p.average]
    have hi : ψ (d.ξ y) * GatePair.f y = ψ (c.ξ (c.inletPos y)) * GatePair.f y := by
      by_cases hy : y ∈ Ioo (1:ℝ) 2
      · rw [hd.inlet y (Ioo_subset_Icc_self hy)]
      · rw [GatePair.f_off y hy,mul_zero,mul_zero]
    have ho : ψ (d.ξ y) * GatePair.g y = ψ (c.ξ (c.outletPos y)) * GatePair.g y := by
      by_cases hy : y ∈ Ioo (3:ℝ) 4
      · rw [hd.outlet y (Ioo_subset_Icc_self hy)]
      · rw [GatePair.g_off y hy,mul_zero,mul_zero]
    linear_combination (-a-b*y) * hi + (a+b*Wall.average c.L p.u) * ho
  · apply setIntegral_congr_fun (measurableSet_Ioo.union measurableSet_Ioo)
    intro z _
    dsimp only [A,B,Wall.q₀,Wall.q₁]
    ring

theorem vorticity_integral (b : ℝ) (i : Fin 2) {ψ : Plane → ℝ} (hψ : Continuous ψ) :
    (∫ y in Ioo (0:ℝ) 5, ψ (d.ξ y) * d.n y i * (b * @GatePair.f p.gates y)) =
    ∫ z in region c, ψ (c.ξ z) * c.n z i * (b * p.u z) := by
  let pair : GatePair := p.gates
  let A (z : ℝ) := ψ (c.ξ z) * c.n z i * b
  have hn : Continuous (fun z => c.n z i) :=
    (PiLp.proj 2 (fun _ : Fin 2 => ℝ) i : Vec →L[ℝ] ℝ).continuous.comp c.regular.continuous
  have hA : Continuous A := ((hψ.comp c.smooth.continuous).mul hn).mul continuous_const
  refine Eq.trans ?_ ((p.integral_pair A (fun _ => 0) hA continuous_const).trans ?_)
  · apply setIntegral_congr_fun measurableSet_Ioo
    intro y _
    dsimp only [A]
    rw [zero_mul,add_zero,mul_assoc _ b]
    by_cases hy : y ∈ Ioo (1:ℝ) 2
    · rw [hd.inlet y (Ioo_subset_Icc_self hy),hd.normal y (Ioo_subset_Icc_self hy)]
    · simp [GatePair.f_off y hy]
  · apply setIntegral_congr_fun (measurableSet_Ioo.union measurableSet_Ioo)
    intro z _
    simp only [A,zero_mul,add_zero,mul_assoc]

end Planar.ArcControl.Densities
