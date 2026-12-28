module
public import SingleControl.MeshEnergyFlux
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! # Validity of the nonlinear product on the physical window -/
@[expose] public noncomputable section
namespace SingleControl.Mesh.Energy
open Set Filter Topology MeasureTheory
open LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse SingleControl.Pulse.Cartesian SingleControl.Pulse.Cartesian.SlotEnergy
open scoped InnerProductSpace ContDiff
set_option maxHeartbeats 800000

open SingleControl.Cone.Rough (time shift_ae)
open SingleControl.Calibration (signedDrift)
variable {E Γ : Set Plane} {s : Pulse.Slot} {g v T A B C R X : ℝ}
  {dom : Domain (interior E) Γ} {z ψ z₁ : Scalar (interior E)} {V H₀ D₀ D₁ : H (interior E)}
  {a b c : ℝ → ℝ} {W Q Z : ℝ → Scalar (interior E)} {P G L F : ℝ → H (interior E)}
variable {u : Flow}

theorem window_products
    (hw : ContinuousOn W (Icc (origin s g) s.stop))
    (hq : TimePacket dom s.r C s.stop Q u) (hr : s.r ≤ 1)
    (hc : 0 ≤ C) (ha : Continuous a) (hg : 0 ≤ g)
    (hZ : EqOn (pre s Q W) Z (Ioo (origin s g) s.stop))
    (hy : ∀ᵐ t ∂volume.restrict (Flux.times s.stop s.r),
      ∀ᵐ x ∂volume.restrict (interior E), ‖(a t • V : H (interior E)) x‖ ≤ C) :
    MemLp (inserted dom s.stop s.r Q Z (fun t => a t • V)) 2 (time s.stop) ∧
    ∀ᵐ t ∂volume, t ∈ Flux.times s.stop s.r → Flux.Valid dom (Q t) (Z t) (a t • V) := by
  have hi : Flux.times s.stop s.r ⊆ Icc (origin s g) s.stop :=
    Icc_subset_Icc_left (sub_le_self _ hg)
  have h := (hw.mono hi).sub hq.cont
  obtain ⟨S,hs⟩ := isCompact_Icc.exists_bound_of_continuousOn h
  have he : W-Q =ᵐ[volume.restrict (Flux.times s.stop s.r)] Z := by
    rw [Flux.times,Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hj : t ∈ Ioo (origin s g) s.stop := ⟨(sub_le_self _ hg).trans_lt ht.1,ht.2⟩
    rw [← hZ hj,pre,Pi.sub_apply,Pi.sub_apply,SlotEnergy.extend,
      indicator_of_mem (show t ∈ Flux.times s.stop s.r from Ioo_subset_Icc_self ht)]
  have hz := (h.aestronglyMeasurable measurableSet_Icc).congr he
  obtain ⟨_,_,hf⟩ := Flux.nonlinear dom C C hc hc
  have hh := hf _ _ s.pos hr _ _ hq (fun t => a t • V)
    (ha.smul continuous_const).aestronglyMeasurable hy |S| (abs_nonneg _) Z hz (by
      filter_upwards [he,ae_restrict_mem measurableSet_Icc] with r hr ht
      exact (congrArg norm hr.symm).trans_le ((hs r ht).trans (le_abs_self _)))
  exact ⟨extend_square (s := s) hh.square s.stop,(ae_restrict_iff' measurableSet_Icc).mp hh.valid⟩

end SingleControl.Mesh.Energy
