module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.FourierControl.LinearizedEnergy

/-! # Euler returns preserve the closed space fixed by a spatial translation -/

@[expose] public noncomputable section
namespace Planar.FourierControl
open Set Filter MeasureTheory FlowAnalysis ControlFoundations Planar.Fourier
open RealSmoothSobolev (SmoothField realize smooth periodic)
open Planar.FourierInteraction
open ControlFoundations.Registry (period period_pos)
open FourierLeray (Frequency Coefficient)
open TorusFourier (fourier TorusL2)
open PhysicalPhaseSpace (solenoidalFields)
open scoped Topology ContDiff ComplexConjugate
attribute [local irreducible] TorusSobolev.HasOrder
set_option maxHeartbeats 1500000

open PhysicalTrajectoryUniqueness (exists_derivativeBound_of_continuous_H3)
open PhysicalTranslation (translate operator operator_realize)
open ViscousProfiles (viscousSobolev)
open PhysicalControlReachability (rhs)

variable {Y : ℝ → SmoothField} {s S : ℝ} {D : SmoothField} {x y : H1}

theorem propagates.bound (hp : propagates Y s S x y) (a b : H1 → ℝ)
    (ha : Continuous a) (hb : Continuous b)
    (h : ∀ W, Linearized Y s S W → a (realize 1 (W S)) ≤ b (realize 1 (W s))) :
    a y ≤ b x := by
  let E : Set (H1 × H1) := {z | a z.2 ≤ b z.1}
  have he : IsClosed E := isClosed_le (ha.comp continuous_snd) (hb.comp continuous_fst)
  have hi : smoothPairs Y s S ⊆ E := by
    rintro _ ⟨W,hw,_,_,rfl⟩
    exact h W hw
  exact (closure_minimal hi he) (show (x,y) ∈ closure (smoothPairs Y s S) from hp)

theorem propagates.fixed (hp : propagates Y s S x y)
    (hY : Motion 0 S Y (fun _ => D)) (hs : s ∈ Icc 0 S)
    {f : H1 → H1} (hf : Continuous f) (hx : f x = x)
    (hmap : ∀ W, Linearized Y s S W → ∃ U, Linearized Y s S U ∧
      realize 1 (U s) = f (realize 1 (W s)) ∧ realize 1 (U S) = f (realize 1 (W S))) :
    f y = y := by
  obtain ⟨M,hM⟩ := exists_derivativeBound_of_continuous_H3 Y (hY.cont 3)
  let gap := fun z : H1 => ‖(f z - z).val‖^2
  have hc : Continuous gap := energy_continuous.comp (hf.sub continuous_id)
  have he : gap y ≤ cost M s S * gap x := by
    refine hp.bound gap (fun z => cost M s S * gap z) hc (continuous_const.mul hc) ?_
    intro W hw
    obtain ⟨U,hu,h₁,h₂⟩ := hmap W hw
    have h := (hu.sub hw).energy hs.2
      (fun t ht => hY.sol t (Icc_subset_Icc_left hs.1 ht))
      (fun t ht => hM t (Icc_subset_Icc_left hs.1 ht))
    rw [map_sub,map_sub,h₁,h₂] at h
    exact h
  have h0 : gap x = 0 := by
    unfold gap
    rw [hx,sub_self]
    change ‖(0 : TorusL2)‖^2 = 0
    simp
  rw [h0,mul_zero] at he
  apply sub_eq_zero.mp
  apply Subtype.ext
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm he (sq_nonneg _)))

/-- The closed graph agrees with the smooth propagation at smooth inputs. -/
theorem propagates.agrees (hp : propagates Y s S x y)
    (hY : Motion 0 S Y (fun _ => D)) (hs : s ∈ Icc 0 S)
    {U : ℝ → SmoothField} (hu : Linearized Y s S U) (hx : realize 1 (U s) = x) :
    y = realize 1 (U S) := by
  obtain ⟨M,hM⟩ := exists_derivativeBound_of_continuous_H3 Y (hY.cont 3)
  have he : ‖(y - realize 1 (U S)).val‖^2 ≤ cost M s S * ‖(x - realize 1 (U s)).val‖^2 := by
    refine hp.bound (fun z => ‖(z - realize 1 (U S)).val‖^2)
      (fun z => cost M s S * ‖(z - realize 1 (U s)).val‖^2)
      (energy_continuous.comp (continuous_id.sub continuous_const))
      (continuous_const.mul (energy_continuous.comp (continuous_id.sub continuous_const))) ?_
    intro W hw
    have h := (hw.sub hu).energy hs.2
      (fun t ht => hY.sol t (Icc_subset_Icc_left hs.1 ht))
      (fun t ht => hM t (Icc_subset_Icc_left hs.1 ht))
    rw [map_sub,map_sub] at h
    exact h
  rw [hx,sub_self,show (0 : H1).val = 0 from rfl,norm_zero,zero_pow (by decide),mul_zero] at he
  apply sub_eq_zero.mp
  apply Subtype.ext
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm he (sq_nonneg _)))

def fixed (p : Plane) : Submodule ℝ H1 :=
  LinearMap.ker (((operator 1 p).restrictScalars ℝ).toLinearMap - LinearMap.id)

theorem mem_fixed {p : Plane} {x : H1} : x ∈ fixed p ↔ operator 1 p x = x :=
  sub_eq_zero

theorem fixed_smooth {p : Plane} {v : SmoothField} :
    realize 1 v ∈ fixed p ↔ translate p v = v := by
  rw [mem_fixed,operator_realize,(RealSmoothSobolev.realize_injective 1).eq_iff]

theorem fixed_returns (p : Plane) : Returns (fixed p) := by
  intro S hS D Y _ _ hY _ h0 _ hd s hs x y hp hx
  have ht := hY.symmetric le_rfl p (fixed_smooth.mp h0) (fun _ _ => fixed_smooth.mp hd)
  apply mem_fixed.mpr
  refine hp.fixed hY hs (operator 1 p).continuous (mem_fixed.mp hx) ?_
  intro W hw
  exact ⟨_,hw.shift p (fun t h => ht t (Icc_subset_Icc_left hs.1 h)),
    (operator_realize 1 p _).symm,(operator_realize 1 p _).symm⟩

theorem generated_fixed {Z : Set Freq} {p : Plane} (h : IsPeriod Z p) :
    generated (Modes.hull phases Z) ≤ fixed p := by
  apply sInf_le (s := {A | admissible (Modes.hull phases Z) A})
  refine ⟨?_,?_,fixed_returns p⟩
  · apply Submodule.span_le.mpr
    rintro v ⟨k,hk,hv⟩
    rcases hv with rfl | rfl
    · exact fixed_smooth.mpr (shift_mode (h k hk) false)
    · exact fixed_smooth.mpr (shift_mode (h k hk) true)
  · change IsClosed {x | x ∈ fixed p}
    simp only [mem_fixed]
    exact isClosed_eq (operator 1 p).continuous continuous_id

end Planar.FourierControl
