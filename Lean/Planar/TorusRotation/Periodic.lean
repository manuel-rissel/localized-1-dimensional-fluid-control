module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.TorusRotation.Tangent
public import Planar.WallEvolution.TimeShifts

/-! # Lemma 4.4 for the torus with constant forcing -/

@[expose] public noncomputable section
namespace Planar.TorusCriterion
open Set Filter MeasureTheory FlowAnalysis ControlFoundations Planar.FourierControl
open RealSmoothSobolev (SmoothField realize smooth periodic)
open PhysicalPhaseSpace (solenoidalFields)
open PhysicalMean (physicalMean)
open TorusSobolev (Sobolev)
open ControlFoundations.PhysicalObservations (strong mem_strong_iff)
open scoped Topology ContDiff
attribute [local irreducible] TorusSobolev.HasOrder
set_option maxHeartbeats 1500000

open RealSmoothSobolev (realize_injective)
open CoreTransportSobolev (projectedMixed)
open ControlFoundations.RotationEquations (mixed)
open ControlFoundations.ScalarForcing (mixed_flip mixed_expand mixed_scale mixed_limit)
open PhysicalControlReachability (rhs)
open PhysicalQuadratic (selfConvection)
open LinearizedVorticityOperator (realize_mixed)
variable {A : Submodule ℝ H1} {u v D F : SmoothField} {Y Z W U : ℝ → SmoothField}
variable {s S t a b : ℝ}

open RotationEquations (mixed_add)
open AdjointMean (average)

def SteadyShift (Y : ℝ → SmoothField) (s : ℝ) : Prop := ∀ t : ℝ, B (Y (t-s)-Y t) = 0

def variation (F : SmoothField) (Y : ℝ → SmoothField) (s t : ℝ) : SmoothField :=
  Y (t-s) + (t-s) • tangent F (Y t)

theorem variation_initial (F : SmoothField) (Y : ℝ → SmoothField) (s : ℝ) :
    variation F Y s s = Y 0 := by simp [variation]

theorem Entire.variation (hy : Entire F Y) (hs : SteadyShift Y s) (S : ℝ) :
    Inhomogeneous Y ((2:ℝ) • F) s S (variation F Y s) := by
  refine ⟨fun t _ => solenoidalFields.add_mem (hy.sol _)
    (solenoidalFields.smul_mem _ (hy.tangent_sol _)),?_⟩
  intro t _
  have h := (hy.deriv 1 (t-s)).scomp t ((hasDerivAt_id' t).sub_const s)
  have he := h.fun_add (((hasDerivAt_id' t).sub_const s).fun_smul (hy.tangent_deriv 1 t))
  simp only [Function.comp_def,one_smul,smul_neg,map_sub,tangent] at he
  simp only [TorusCriterion.variation,map_add,map_smul,mixed_add,mixed_scale,
    mixed_flip 1 (Y t) (Y (t-s)),mixed_shift 1 (hs t),two_smul,tangent,map_sub]
  convert he using 1
  abel

theorem Entire.variation_end (hy : Entire F Y) (hc : IsClosed (A : Set H1))
    (hp : PreservesFrom A Y S) (hs : s ∈ Icc (0:ℝ) S) (he : SteadyShift Y s)
    (h₀ : realize 1 (Y 0) ∈ A) (hf : realize 1 F ∈ A) :
    realize 1 (Y (S-s)) + (S-s) • realize 1 (tangent F (Y S)) ∈ A := by
  have hm : physicalMean ((2:ℝ) • F) = 0 := by
    change average ((2:ℝ) • F) = 0
    rw [map_smul,show average F = 0 from hy.zero,smul_zero]
  have h := constant_return (hy.driven S) hs hc hp (solenoidalFields.smul_mem _ hy.force)
    hm (by rw [map_smul]; exact A.smul_mem _ hf) (hy.variation he S)
    (by rw [variation_initial]; exact hy.mean 0) (by rwa [variation_initial])
  rwa [TorusCriterion.variation,map_add,map_smul] at h

theorem Entire.period_step (hy : Entire F Y) (hc : IsClosed (A : Set H1)) (hr : Returns A)
    (hS : 0 < S) (hY : Function.Periodic Y S) (hs : s ∈ Icc (0:ℝ) S)
    (he : SteadyShift Y s) (h₀ : realize 1 (Y 0) ∈ A) (hf : realize 1 F ∈ A) :
    realize 1 (Y (-s)) ∈ A := by
  have hend : Y S = Y 0 := by simpa only [zero_add] using hY 0
  have hp := linear_preserves (hy.driven S) hr hS hy.zero (fun _ _ => hy.mean _) h₀
    (by rwa [hend]) hf
  have hz : SteadyShift Y 0 := by
    intro t
    simp only [sub_zero,sub_self]
    apply realize_injective 1
    rw [map_zero,B,map_smul,realize_mixed]
    have h0 := mixed_scale 1 (0:SmoothField) (0:SmoothField) 0
    rw [zero_smul,zero_smul] at h0
    rw [show projectedMixed 1 (0:SmoothField) (0:SmoothField) (smooth _) (smooth _)
      (periodic _) (periodic _) = 0 from h0,smul_zero]
  have ht := hy.variation_end hc hp (left_mem_Icc.mpr hS.le) hz h₀ hf
  rw [sub_zero,hend] at ht
  have hd := A.sub_mem ht h₀
  rw [add_sub_cancel_left] at hd
  have hD : realize 1 (tangent F (Y S)) ∈ A := by
    rw [hend]
    simpa only [inv_smul_smul₀ hS.ne'] using A.smul_mem S⁻¹ hd
  have h := A.sub_mem (hy.variation_end hc hp hs he h₀ hf) (A.smul_mem (S-s) hD)
  rwa [add_sub_cancel_right,show S-s = -s+S by ring,hY] at h

/-- Lemma 4.4 on the torus, with an arbitrary smooth constant force. -/
theorem periodic_return_rule (hy : Entire F Y) (hc : IsClosed (A : Set H1)) (hr : Returns A)
    (hS : 0 < S) (hY : Function.Periodic Y S)
    (h₀ : realize 1 (Y 0) ∈ A) (hf : realize 1 F ∈ A)
    (hab : a < b) (hi : Ioo a b ⊆ Ioo 0 S) (hd : ∀ s ∈ Ioo a b, SteadyShift Y s)
    (t : ℝ) : realize 1 (Y t) ∈ A := by
  refine Planar.Interior.WallEvolution.cover_period (p := fun v => realize 1 v ∈ A)
    hS hY hab ?_ h₀ t
  intro u s hu hs
  have hp : Function.Periodic (fun t => Y (u+t)) S := fun t => by simpa only [add_assoc] using hY (u+t)
  have he : SteadyShift (fun t => Y (u+t)) s := by
    intro t
    simp only [← add_sub_assoc]
    exact hd s hs _
  simpa only [sub_eq_add_neg] using (hy.shift u).period_step hc hr hS hp
    (Ioo_subset_Icc_self (hi hs)) he (by rwa [add_zero]) hf

end Planar.TorusCriterion
