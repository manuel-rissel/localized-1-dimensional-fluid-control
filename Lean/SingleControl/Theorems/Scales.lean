module
public import SingleControl.Theorems.ScalesMoments
public import SingleControl.Theorems.ScalesRadial
public import SingleControl.Theorems.ScalesTorus

/-! # A sequence of scales

Theorems `bounded` and `torus` give the two physical criteria of Corollary 5.5.
The constructor `radialAnnuli` specializes them to the radial data.
-/

@[expose] public noncomputable section
namespace SingleControl.Theorems.Scales
open Set Filter
open FlowAnalysis ControlFoundations Planar.TorusCriterion
open RealSmoothSobolev (SmoothField realize)
open TorusSobolev (Sobolev)
open PhysicalObservations (strong mem_strong_iff)
open Planar.Interior.Shifts (disk mem_disk disk_open)
open SingleControl.InteriorBridge.Scales (Annuli)
open scoped Topology ContDiff
attribute [local irreducible] TorusSobolev.HasOrder
local notation "P" => (ℝ × ℝ)

/-- A common chart for all terms of the tail at a given physical centre.
The chart and cutoff can be chosen after the centre. -/
theorem good_iff_chart (m : ℕ) (E : Submodule ℝ (Sobolev (m:ℝ))) (a : Annuli)
    (q : Registry.Torus) :
    Good m E a q ↔ ∃ (O : Set P) (y : P) (N : ℕ), Flat O ∧ centre y = q ∧
      (∀ i ≥ N, closure (disk y (a.R i)) ⊆ O) ∧
      FiniteDimensional ℝ (Submodule.span ℝ
        ((fun i => E.mkQ (realize m (torusField a q i))) '' Ici N)) := by
  rw [Good,← tail_iff_safe _ (safe_torus a)]
  constructor
  · intro h
    obtain ⟨y,rfl⟩ := centre_surjective q
    have hr : (0:ℝ) < 1/4 := by norm_num
    have hy : y ∈ disk y (1/4) := (mem_disk hr).mpr (by simp)
    obtain ⟨N,hN,hf⟩ := (tail_iff_safe _ (fits a (disk_open _ _) hy)).mp h
    exact ⟨_,y,N,TorusStress.flat y hr (by norm_num),rfl,hN,hf⟩
  rintro ⟨_,_,N,_,_,_,h⟩
  exact ⟨N,h⟩

/-- The torus analogue of the single-generator formula `rank_one`.
Every compact stream in any chart represents the zero class. -/
theorem torus_rank_zero {m : ℕ} {H : Submodule ℝ SmoothField}
    (hm : m ≤ 1) (k : Energy.Forcing) (hH : H ≤ (strong m).comap (realize m))
    (h : Energy.Torus.Local m (Energy.Torus.space m k H))
    {D : Set P} (f : Tests D) :
    (Energy.Torus.space m k H).mkQ (realize m (testField f)) = 0 := by
  obtain ⟨_,hc,hs⟩ := Energy.Torus.admissible_space m k H
  rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  apply Energy.Torus.local_sources hm hc hs (Energy.Torus.mean_zero (k := k) hH) h
  rw [mem_strong_iff]
  exact ⟨_,wrap_sol _,wrap_mean _,rfl⟩

end SingleControl.Theorems.Scales
