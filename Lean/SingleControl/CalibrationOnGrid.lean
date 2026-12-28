module
public import SingleControl.CalibrationSmallRound
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # The physical signed grid implies joint availability -/

@[expose] public noncomputable section
namespace SingleControl.Calibration
open Set Real Filter Topology MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse SingleControl.Pulse.Cartesian SingleControl.Cone.Rough
open scoped InnerProductSpace
set_option maxHeartbeats 1500000

open Planar.ArcControl


open Signed CollarWave Cone.Passive Separate MeasureTheory
open SingleControl.WavePacket SingleControl.WavePacket.Word

theorem Clocked.compact (h : Clocked) : Signed.CompactGrid := by
  intro A E Γ dom c p L δ R t u τ f B₀ I U F q e j ψ tube v₀ a band z hψ hz
    b prep m K α b₀ M N gain lo hi B J O plan S η ε H l hS hη hε
    K₀ P _ _ _ _ _ _ X drive A₀ D G Z I₀ J₀ a₀ a₁ s hA hD hc ho hO ha hab hb hs hsup hg hread
  obtain ⟨H₀,hH,hY⟩ := profile_bound v₀.lift dom
  obtain ⟨r,hr⟩ := amplitude_exists S (Clock.refund_smooth a₀).continuous
  choose U₀ hU using fun k => amplitude_exists S (hA.valid k).smooth.continuous
  choose R₀ hR using fun k => amplitude_exists S (hD.valid k).smooth.continuous
  obtain ⟨C,hbase,hcorr⟩ := channels_refund hA hU hr dom hH hY
  obtain ⟨base,hbase⟩ := hbase
  obtain ⟨θ,hθ,hcase⟩ := angle_sequence hη a₀ a₁ α gain b plan.cells
  let d := angleCost a₀ a₁ α gain b ∘ θ
  let μ := meanShift gain b ∘ θ
  let hD' := fun n => hcorr (d n) (hcase n).2.1
  let D' := fun n => (hD' n).choose
  obtain ⟨W₀,_,hM⟩ := drift_multiplier dom m α b₀ gain
  let ht := fun n => hM (θ n) (hcase n).1.le
  let M' := fun n => (ht n).choose
  have runs (n : ℕ) : Nonempty (Round tube dom l a₀ a₁ s (μ n) X drive v₀.q z v₀.Y₀ p.u A₀ D
      (fun k => U₀ k + d n • r) R₀ G Z (D' n) (M' n) v₀.M η ε
      (correctionConstant gain M B J lo hi * θ n * √L)) := by
    obtain ⟨W,G₁,D₁,hD₁,ht'⟩ := (hcase n).2.2.2
    exact h.round plan hψ hz hS hη hε X drive hA hD hc ho hO ha hab hb hs hsup hU hR hr
      (hcase n).1 hD₁ (hcase n).2.2.1 (hD' n).choose_spec (ht n).choose_spec.2 ht'
  have hu := union_subset_iff.mp hsup
  have h₁ (k) := (hA.common k).trans hu.1
  have h₂ (k) := (hD.common k).trans hu.2
  have h₃ := fun k => paired_signal (hg k) v₀.trace hz (hU k) (hR k)
  have hs₀ := ha.trans (hab.trans hb)
  have hd : Tendsto d atTop (𝓝 0) := (Signed.grid_cost a₀ a₁ α gain b).comp hθ
  have hμ : Tendsto μ atTop (𝓝 0) := (mean_zero gain b).comp hθ
  exact two_limits hY hs₀ hs hbase hR h₂ h₃
    (fun k => paired_idle hs₀.le hb.le (h₁ k) (h₂ k) (hU k) (hR k) (h₃ k))
    (fun k v => (hread k v _).mpr rfl) (tendsto_nhdsWithin_iff.mp hθ).1 hd hμ
    (fun n => (ht n).choose_spec.1) (fun n => (hD' n).choose_spec)
    (fun n => (runs n).some)

theorem Clocked.boundary (h : Clocked) : SingleControl.Wall.BoundaryStatement :=
  Signed.CompactGrid.boundary (Clocked.compact h)

end SingleControl.Calibration
