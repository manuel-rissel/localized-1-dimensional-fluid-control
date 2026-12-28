module
public import SingleControl.MeshEnergyLocal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! # Zero trace after subtracting the matching packet -/
@[expose] public noncomputable section
namespace SingleControl.Mesh.Energy
open Set Filter Topology MeasureTheory
open LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse SingleControl.Pulse.Cartesian SingleControl.Pulse.Cartesian.SlotEnergy
open scoped InnerProductSpace ContDiff
set_option maxHeartbeats 800000

open SingleControl.Cone.Rough (time shift_ae)
open SingleControl.Calibration (signedDrift)
variable {Ω Γ : Set Plane} {s : Pulse.Slot} {g v T A B C R X : ℝ}
  {dom : Domain Ω Γ} {z ψ z₁ : Scalar Ω} {V H₀ D₀ D₁ : H Ω}
  {a b c : ℝ → ℝ} {W Q Z : ℝ → Scalar Ω} {P G L F : ℝ → H Ω}

theorem local_graph (m : Local dom s g V a b c z z₁ D₀ D₁ W F G P)
    (hc : Function.support c ⊆ s.window)
    (hQ : ∀ᵐ t ∂volume.restrict (Flux.times s.stop s.r),
      DirichletGraph (Q t-c t • z₁) (L t-c t • D₁)) :
    ∀ᵐ r ∂time (span s g), let t := shift s g r;
      DirichletGraph (lifted s Q W a z t) (homGrad s L G a D₀ t) := by
  have hb := (ae_restrict_iff' measurableSet_Icc).mp hQ
  filter_upwards [m.graph,(shift_measure s g).quasiMeasurePreserving.ae
    (ae_restrict_of_ae hb)] with r hr hq
  let t := shift s g r
  change DirichletGraph (W t-a t • z-c t • z₁) (G t-a t • D₀-c t • D₁) at hr
  change DirichletGraph (lifted s Q W a z t) (homGrad s L G a D₀ t)
  by_cases ht : t ∈ Flux.times s.stop s.r
  · have hsub := hr.sub (hq ht)
    simp only [lifted,pre,Pi.sub_apply,homGrad,diffusion,SlotEnergy.extend,indicator_of_mem ht]
    convert hsub using 1 <;> abel
  have h₀ : c t = 0 := Function.notMem_support.mp (fun h => ht (Ioo_subset_Icc_self (hc h)))
  simp only [lifted,pre,Pi.sub_apply,homGrad,diffusion,SlotEnergy.extend,indicator_of_notMem ht,h₀,
    zero_smul,sub_zero] at hr ⊢
  exact hr

end SingleControl.Mesh.Energy
