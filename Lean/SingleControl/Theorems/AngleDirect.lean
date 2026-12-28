module
public import SingleControl.Theorems.AngleBudget

/-! # Direct calibration of the physical packet before the final free interval -/

@[expose] public noncomputable section
namespace SingleControl.SignedRealization
open SingleControl.Calibration
open Set Real Filter Topology MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse SingleControl.Pulse.Cartesian SingleControl.Cone.Rough
open Planar.ArcControl
open Signed CollarWave Cone.Passive Separate MeasureTheory
open SingleControl.WavePacket SingleControl.WavePacket.Word

/-- The uniform stability estimate fixes the angle before the physical
clock and limiting wall error are chosen. A fine mesh is then enough. -/
theorem direct_grid : DirectGrid := by
  intro A E Γ dom c p I L δ R t u τ f B₀ U F q e j _ ψ tube v₀ a band z hψ hz
    b prep m K α b₀ M N gain lo hi B J O plan S η ε H l hS hη hε
    K₀ P _ _ _ _ _ _ X drive A₀ D G Z I₀ J₀ a₀ a₁ s hA hD hc ho hO ha hab hb hs hsup hg hread
  obtain ⟨H₀,hH,hY⟩ := profile_bound v₀.lift dom
  obtain ⟨r,hr⟩ := amplitude_exists S (Clock.refund_smooth a₀).continuous
  choose U₀ hU using fun k => amplitude_exists S (hA.valid k).smooth.continuous
  choose R₀ hR using fun k => amplitude_exists S (hD.valid k).smooth.continuous
  obtain ⟨C,hbase,hcorr⟩ := channels_refund hA hU hr dom hH hY
  obtain ⟨base,hbase⟩ := hbase
  have hu := union_subset_iff.mp hsup
  have h₁ (k) := (hA.common k).trans hu.1
  have h₂ (k) := (hD.common k).trans hu.2
  have h₃ := fun k => paired_signal (hg k) v₀.trace hz (hU k) (hR k)
  have hs₀ := ha.trans (hab.trans hb)
  refine (packet_family_error tube dom l v₀ m hs₀.le hs a₀ a₁ α b₀ b r
    (correctionConstant gain M B J lo hi) plan.gain_pos hA hD hU hR hbase h₃
    (fun k => paired_idle hs₀.le hb.le (h₁ k) (h₂ k) (hU k) (hR k) (h₃ k))
    (fun k v => (hread k v _).mpr rfl)).elim ?_
  intro C₀ he
  refine ((plan.cells.and (angle_budget hη hε a₀ a₁ α gain C₀ b)).exists).elim ?_
  intro θ hθ
  obtain ⟨hpos,hone,ht,he',habs,hcost⟩ := hθ.2
  refine (hcorr (angleCost a₀ a₁ α gain b θ) habs).elim ?_
  intro D' hd
  obtain ⟨W₀,_,hM⟩ := drift_multiplier dom m α b₀ gain
  refine (hM θ hpos.le).elim ?_
  intro M' hM'
  obtain ⟨W,G₁,D₁,hD₁,ht'⟩ := hθ.1
  refine (physical_round_essential (G₀ := G) (Z := Z) (l₀ := l)
    plan hψ hz hS hη hε X drive hA hD hc ho hO ha hab hb hs hsup hU hR hr
    hpos hD₁ hcost hd hM'.2 ht').elim ?_
  intro Q _
  exact Q.of_half_error hA hD hε
    (fun w => (he.2 ⟨hpos.le,hone⟩ ht hd hM'.2 Q w).trans he'.le)
    (fun k y z' => (hread k y z').mp)

/-- The one-profile rule with a common compact-family mesh at the chosen angle. -/
theorem on_grid_by_estimate : OnGrid := DirectGrid.onGrid direct_grid

end SingleControl.SignedRealization
