module
public import SingleControl.Theorems.RangeBounded
public import SingleControl.Theorems.RangeTorus

/-! # Linear matching from nonlinear matching

The range-reduction argument applies in particular to the finite-family
version of the local control criterion on the torus.
-/

@[expose] public noncomputable section
namespace SingleControl.Theorems

open Set Filter MeasureTheory FlowAnalysis ControlFoundations ControlFoundations.Registry
open Planar.FiniteControls (Controls total energy_data energy_total)
open ControlFoundations.SobolevObservations (forget)
open SingleControl.PeriodicExtra (Formula)
open scoped ContDiff Topology
attribute [local irreducible] TorusSobolev.HasOrder

/-- The conclusion of Theorem 2.3 in its linear form, for all orders and
any terminal window, as a consequence of the nonlinear statement. -/
theorem RangeReduction.periodic_controls {e : ℂ ≃ₗᵢ[ℝ] ℂ} {W : C(Torus, Plane)}
    {z : Plane} {a : ℝ} (ha : 0 < a)
    (hi : InjOn toTorus {x : Plane | ActuatorFormula.radius (x-z) ≤ 3*a})
    (hw : Formula e W z a) : SingleControl.Periodic.Controls W := by
  intro ν T b ε hν hb hT hε r k f hf hr x hx v hv L
  obtain ⟨α,hα,hc,ht,u,hu,hm,y,hy,_,hd,he⟩ :=
    RangeReduction.periodic_linear ha hi hw hν hb hT hε hx hf hr v hv univ_mem L
  exact ⟨α,hα,hc,ht,u,hu,hm,y,hy,hd,he⟩

/-- Any finite family of mean-zero profiles satisfying the nonlinear
control property satisfies the old linear matching property. -/
theorem FamilyControls.linear {ι : Type} [Fintype ι] {P : ι → C(Torus, Plane)}
    (h : FamilyControls P) (hp : ∀ i, mean (toL2 (P i)) = 0) : Controls P := by
  intro ν T ε hν hT hε r k _ f hf hr x hx v hv L
  obtain ⟨n,hn,G,hg,hs,he⟩ := RangeReduction.periodic_test v L
  obtain ⟨c,hc,u,hu,y,hy,_,hd,hm⟩ :=
    h ν T ε hν hT hε r n hn f hf hr x hx v hv univ univ_mem G hg.contDiffOn hs
  have hforce (t : ℝ) : mean (total f P c t) = mean (f t) := by
    rw [← ForcedMean.meanCLM_apply, total, map_add, map_sum]
    simp only [map_smul, ForcedMean.meanCLM_apply, hp, smul_zero, Finset.sum_const_zero, add_zero]
  obtain ⟨hf',hr'⟩ := energy_total (energy_data hf) hr P hc
  refine ⟨c,hc,u,hu,y,hy,hd,he y ?_ hm⟩
  rw [hy,hv,Planar.Periodic.energy_mean hT hx hf' hr' hu]
  simp only [hforce]

end SingleControl.Theorems
