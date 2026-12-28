module

public import Planar.InletProof.NormalizedPair

/-! # Boundary equations after undoing the change of controls -/

@[expose] public noncomputable section
namespace Planar.InletProof
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane}
set_option maxHeartbeats 1500000

open ArcControl
variable {c : Arcs Ω Γ} {p : Densities c} {q φ : ℝ → ℝ}
  {d : Chart Ω (frontier Ω)} (hd : c.Aligned d)

theorem pull_flux (p : Densities c) (y : ℝ) :
    pull c (flux p) y = @GatePair.g p.gates y - @GatePair.f p.gates y := by
  by_cases hi : y ∈ Ioo (1:ℝ) 2
  · have ho : y ∉ Ioo (3:ℝ) 4 := fun h => by linarith [hi.2,h.1]
    rw [pull_inlet _ _ hi,flux_in p (c.inlet_iff.mpr hi),
      @GatePair.g_off p.gates _ ho,mul_neg,zero_sub]
    rfl
  rw [@GatePair.f_off p.gates _ hi,sub_zero]
  by_cases ho : y ∈ Ioo (3:ℝ) 4
  · rw [pull_outlet _ _ ho,flux_out p (c.outlet_iff.mpr ho)]
    rfl
  rw [pull_off _ _ (by simp [hi,ho]),@GatePair.g_off p.gates _ ho]

include hd in
theorem recover_normal (h : Saturates p q φ) (N : Normalization p q) (a b : ℝ)
    {ψ : Plane → ℝ} (hψ : ContDiff ℝ ∞ ψ) :
    (∫ y in Ioo (0:ℝ) 5, ψ (d.ξ y) *
      (a • @GatePair.P₁ (normalized h N) y + b • @GatePair.P₂ (normalized h N) y).1) =
    ∫ z in ArcControl.region c, ψ (c.ξ z) *
      ((a + 3/2 * b) * Wall.q₀ p.u p.v z + (N.scale*b) * q z) := by
  let w := a • flux p + b • mixed p q N.scale
  have hw : OnArcs c w := ((flux_on p).scale a).add ((mixed_on h _).scale b)
  have hi := hw.weighted (ψ ∘ c.ξ) (ψ ∘ d.ξ) (hψ.comp c.smooth)
    (fun y hy => congrArg ψ (hd.inlet y (Ioo_subset_Icc_self hy)))
    (fun y hy => Or.inl (congrArg ψ (hd.outlet y (Ioo_subset_Icc_self hy))))
  refine Eq.trans ?_ (hi.trans ?_)
  · apply setIntegral_congr_fun measurableSet_Ioo
    intro y _
    simp only [w,map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Function.comp_apply,
      pull_flux]
    rfl
  · apply setIntegral_congr_fun (measurableSet_Ioo.union measurableSet_Ioo)
    intro z _
    simp only [w,mixed,flux,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Function.comp_apply]
    ring

include hd in
theorem recover_trace (h : Saturates p q φ) (N : Normalization p q) (b : ℝ) (i : Fin 2)
    {ψ : Plane → ℝ} (hψ : ContDiff ℝ ∞ ψ) :
    (∫ y in Ioo (0:ℝ) 5, ψ (d.ξ y) * d.n y i * (b * @GatePair.trace (normalized h N) y)) =
    ∫ z in ArcControl.region c, ψ (c.ξ z) * c.n z i * (N.scale*b * φ z) := by
  have hn : ContDiff ℝ ∞ (fun z => c.n z i) :=
    (PiLp.proj 2 (fun _ : Fin 2 => ℝ) i : Vec →L[ℝ] ℝ).contDiff.comp c.regular
  have he : OnArcs c (b • N.scale • φ) := ((vorticity_on h).scale _).scale _
  refine Eq.trans ?_ ((he.weighted (fun z => ψ (c.ξ z) * c.n z i)
    (fun y => ψ (d.ξ y) * d.n y i) ((hψ.comp c.smooth).mul hn) ?_ ?_).trans ?_)
  · apply setIntegral_congr_fun measurableSet_Ioo
    intro y _
    rw [map_smul]
    rfl
  · intro y hy
    rw [hd.inlet y (Ioo_subset_Icc_self hy),hd.normal y (Ioo_subset_Icc_self hy)]
  · intro y hy
    have ho : c.outletPos y ∉ Ioo 0 c.L :=
      fun hm => by linarith [hm.2,(c.outlet_iff.mpr hy).1,c.gap]
    exact Or.inr (by simp [h.2.2.2.1 _ ho])
  · apply setIntegral_congr_fun (measurableSet_Ioo.union measurableSet_Ioo)
    intro z _
    simp only [Pi.smul_apply,smul_eq_mul]
    ring

theorem combined_control {T Δ : ℝ} {α β : ℝ → ℝ} (ha : Control T Δ α)
    (hb : Control T Δ β) (a b : ℝ) : Control T Δ (a • α + b • β) :=
  ⟨(ha.smooth.const_smul a).add (hb.smooth.const_smul b),
    (ha.compact.smul_left (f := fun _ => a)).add (hb.compact.smul_left (f := fun _ => b)),
    (tsupport_add _ _).trans (union_subset
      ((tsupport_smul_subset_right (fun _ => a) _).trans ha.support)
      ((tsupport_smul_subset_right (fun _ => b) _).trans hb.support))⟩

end Planar.InletProof
