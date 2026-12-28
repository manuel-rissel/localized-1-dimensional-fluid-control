module
public import SingleControl.CirculationDelayLimit
public import SingleControl.FreeEvolution

/-! # Restoring circulation convergence by a positive free delay -/

@[expose] public noncomputable section
namespace SingleControl.CirculationDelay
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar.Interior SingleControl.FreeEvolution
open SingleControl.Reset (Drive)
open SingleControl.Chart (disk disk_domain)
open scoped Topology

variable {l L T b : ℝ}
  {S : ℝ → ℝ → Parameters disk (X disk) l L T → X disk}

/-- The free endpoint for any fixed positive delay is continuous from the
energy norm into the strong topology. Uniqueness identifies the smoothing map
with the same two-time evolution used for strong initial data. -/
theorem after_delay {w : ℕ → X disk} (hw₀ : Tendsto (fun n => val disk (w n)) atTop
    (𝓝 (val disk solid))) (hS : Evolves (val disk) l L T S) (hl : 0 < l)
    (hb : b ∈ Ico 0 T) (ν : Icc l L) (f : Drive disk T) :
    Tendsto (fun n => S T b (w n,ν,f)) atTop (𝓝 (S T b (solid,ν,f))) ∧
    Tendsto (fun n => circulation (S T b (w n,ν,f))) atTop
      (𝓝 (circulation (S T b (solid,ν,f)))) := by
  have hd : T-b ∈ Ioc 0 T := ⟨sub_pos.mpr hb.2,sub_le_self _ hb.1⟩
  obtain ⟨U,hU⟩ := smoothing disk_domain hd hl (ν.property.1.trans ν.property.2)
  let W (x : Energy disk) := U (b,T,x,ν,f)
  have hw : Continuous W := U.continuous.comp (continuous_const.prodMk
    (continuous_const.prodMk (continuous_id.prodMk continuous_const)))
  have he (x : X disk) : W (energy disk x) = S T b (x,ν,f) := by
    obtain ⟨a,ha⟩ := hU b T hb.1 hb.2.le le_rfl (energy disk x,ν,f) f EventuallyEq.rfl
    obtain ⟨q,hq⟩ := hS.flow b T hb.1 hb.2.le le_rfl (x,ν,f) f EventuallyEq.rfl
    have hi := Planar.FreeControl.shift (Lp.memLp f) hb.1 (le_refl T)
    have hu := (a.unique q disk_domain (hl.trans_le ν.property.1) hi).1
      (right_mem_Icc.mpr hd.1.le)
    apply val_injective disk_domain.isOpen
    simpa only [W,add_sub_cancel] using
      (ha _ ⟨le_rfl,le_rfl⟩).trans (hu.trans (hq _ (right_mem_Icc.mpr hd.1.le)).symm)
  have hs : Tendsto (fun n => S T b (w n,ν,f)) atTop (𝓝 (S T b (solid,ν,f))) := by
    have hs₀ : Tendsto (fun n => energy disk (w n)) atTop (𝓝 (energy disk solid)) :=
      tendsto_subtype_rng.mpr hw₀
    simpa only [Function.comp_def,he] using (hw.tendsto _).comp hs₀
  obtain ⟨C,hC⟩ := circulation_linear
  refine ⟨hs,?_⟩
  simpa only [Function.comp_def,hC] using (C.continuous.tendsto _).comp hs

/-- Choose the delay once, before letting n tend to infinity. Both the
strong error and the error in circulation of the reference can be made
arbitrarily small. The viscosity and force are fixed independently of n. -/
theorem delay (hT : 0 < T) (hl : 0 < l) (hL : l ≤ L) :
    ∃ S, Evolves (val disk) l L T S ∧
      ∀ (ν : Icc l L) (f : Drive disk T) (ε η : ℝ), 0 < ε → 0 < η →
        ∃ b ∈ Ioo 0 T, T-b < η ∧
          ‖S T b (solid,ν,f) - solid‖ < ε ∧
          |circulation (S T b (solid,ν,f)) - 2 * Real.pi| < ε ∧
          Tendsto (fun n => S T b (truncated n,ν,f)) atTop (𝓝 (S T b (solid,ν,f))) ∧
          Tendsto (fun n => circulation (S T b (truncated n,ν,f))) atTop
            (𝓝 (circulation (S T b (solid,ν,f)))) := by
  obtain ⟨S,hS,_⟩ := (joint_evolution disk_domain hT hl hL).2
  refine ⟨S,hS,?_⟩
  intro ν f ε η hε hη
  let P := (solid,ν,f)
  have hs : Continuous (fun t => S T t P) :=
    hS.continuous.comp (continuous_id.prodMk (continuous_const (y := (T,P))))
  have ht : Tendsto (fun t => S T t P) (𝓝[<] T) (𝓝 solid) := by
    have h := (hs.tendsto T).mono_left (nhdsWithin_le_nhds (s := Iio T))
    rw [hS.initial T (right_mem_Icc.mpr hT.le)] at h
    exact h
  obtain ⟨C,hC⟩ := circulation_linear
  have hc : Tendsto (fun t => circulation (S T t P)) (𝓝[<] T) (𝓝 (2 * Real.pi)) := by
    simpa only [Function.comp_def,hC,solid_circulation] using (C.continuous.tendsto _).comp ht
  have he : ∀ᶠ b in 𝓝[<] T, b ∈ Ioo 0 T ∧ T-b < η ∧
      ‖S T b P - solid‖ < ε ∧ |circulation (S T b P) - 2 * Real.pi| < ε := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hT),
      mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (sub_lt_self T hη)),
      Metric.tendsto_nhds.mp ht ε hε,Metric.tendsto_nhds.mp hc ε hε] with b hb h₀ hη' hu hv
    rw [dist_eq_norm] at hu
    rw [Real.dist_eq] at hv
    exact ⟨⟨h₀,hb⟩,sub_lt_comm.mp hη',hu,hv⟩
  obtain ⟨b,hb,hd,hu,hv⟩ := he.exists
  exact ⟨b,hb,hd,hu,hv,after_delay strong_L2 hS hl ⟨hb.1.le,hb.2⟩ ν f⟩

end SingleControl.CirculationDelay
