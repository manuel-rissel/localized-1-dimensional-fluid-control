module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.WeakTest
public import ControlFoundations.ForceBochner
public import ControlFoundations.Momentum

/-!
# Regularity of the total force

Adding a continuous scalar multiple of a smooth physical profile preserves
the full prescribed force hypothesis, including reality of both components.
This applies in particular to the single smooth actuator.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.EnergyComparison

open Set MeasureTheory Registry FlowAnalysis
open scoped ComplexConjugate

attribute [local irreducible] TorusSobolev.HasOrder

variable {r : ℕ} {T : ℝ} {f : ℝ → L2}

theorem prescribed_add_profile (hf : PrescribedForce r T f)
    {g : C(Torus, Plane)} (hg : IsSmooth g) {a : ℝ → ℝ} (ha : Continuous a) :
    PrescribedForce r T (fun t => f t + a t • toL2 g) := by
  let m := max 2 r - 1
  let v := PeriodRealSobolev.realize period_pos (m : ℝ) (WeakTest.spatial g hg)
  have hv : v.val = toL2 g := by
    rw [WeakTest.toL2_spatial g hg]
    exact PeriodRealSobolev.realize_underlying _ _ _
  have hc : Continuous (fun t => a t • v) := ha.smul continuous_const
  have hm : MemLp (fun t => a t • v) 2 (volume.restrict (Icc 0 T)) := by
    apply (memLp_two_iff_integrable_sq_norm hc.stronglyMeasurable.aestronglyMeasurable).mpr
    exact ContinuousOn.integrableOn_compact isCompact_Icc (hc.norm.pow 2).continuousOn
  constructor
  · obtain ⟨w,hw,he⟩ := ForceBochner.memL2Hs_iff.mp hf.1
    refine ForceBochner.memL2Hs_iff.mpr ⟨_,hw.add hm,?_⟩
    filter_upwards [he] with t ht
    change (w t).val + a t • v.val = f t + a t • toL2 g
    rw [ht,hv]
    rfl
  · filter_upwards [hf.2] with t ht
    intro i
    have hp : (fun q => (f t + a t • toL2 g) i q) =ᵐ[haar]
        (fun q => f t i q + (a t • toL2 g) i q) :=
      Lp.coeFn_add (f t i) ((a t • toL2 g) i)
    have hs : (fun q => (a t • toL2 g) i q) =ᵐ[haar]
        (fun q => a t • toL2 g i q) := Lp.coeFn_smul (a t) (toL2 g i)
    filter_upwards [hp,hs,ht i,Momentum.toL2_component_ae g i] with q hq hq' h₁ h₂
    simp only [hq,hq',map_add,h₁,Complex.real_smul,h₂,map_mul,Complex.conj_ofReal]

theorem prescribed_total (hf : PrescribedForce r T f)
    {ω : Set Torus} {g : Fin 2 → C(Torus, Plane)} (hg : Registry.Profiles ω g)
    {c : Fin 2 → ℝ → ℝ} (hc : Admissible T c) :
    PrescribedForce r T (totalForce f g c) := by
  have h := prescribed_add_profile
    (prescribed_add_profile hf (hg.1 0) (hc 0).1.continuous)
    (hg.1 1) (hc 1).1.continuous
  unfold totalForce forcing
  simpa only [Fin.sum_univ_two,add_assoc] using h

end ControlFoundations.EnergyComparison
