module
public import SingleControl.Theorems.FourierPhases

/-! # Obstruction for one scalar multiplying two Fourier frequency pairs

For independent frequencies use central oddness. In the collinear case
the whole trajectory inherits a nontrivial translation symmetry. Both
arguments apply to the physical solution started from rest.
-/

@[expose] public noncomputable section
namespace SingleControl.Theorems
open Set Filter MeasureTheory FlowAnalysis ControlFoundations Planar Planar.Fourier Planar.FourierControl
open RealSmoothSobolev (SmoothField realize smooth periodic)
open Planar.FourierInteraction
open ControlFoundations.Registry (period period_pos)
open FourierLeray (Frequency Coefficient)
open TorusFourier (fourier TorusL2)
open PhysicalPhaseSpace (solenoidalFields)
open PhysicalMean (physicalMean)
open PhysicalObservations (representativeField)
open scoped Topology ContDiff ComplexConjugate
attribute [local irreducible] TorusSobolev.HasOrder

namespace HalfTurn
open PhysicalTranslation (translate operator operator_realize)
open PhysicalObservations (mem_strong_iff)
variable {k l : Freq} {Z : Set Freq} {u : SmoothField}

/-- In the finite case the support restriction implies membership in the
real span of the phases. Solenoidality and the mean are imposed on u. -/
theorem mem_hull_of_support [Fintype Z] (hu : u ∈ solenoidalFields)
    (hz : physicalMean u = 0) (hs : Supported Z (realize 0 u).val) :
    u ∈ Modes.hull phases Z := by
  have he := supported_dense 0 ((mem_strong_iff 0 _).mpr ⟨u,hu,hz,rfl⟩) hs
  exact mem_hull_image ((hull_closed 0).closure_subset he)

/-- Any period of the allowed frequencies is also a period of all
smooth endpoints from rest driven by a single fixed linear combination. -/
theorem fixed_endpoints {p : ℝ × ℝ} (hp : IsPeriod Z p) (hu : u ∈ Modes.hull phases Z)
    {x : TorusSobolev.Sobolev ((0:ℕ):ℝ)}
    (hx : x ∈ closure (TerminalSet (fun _ : Unit => u))) :
    operator 0 p x = x := by
  have he := fixed_smooth.mp
    (generated_fixed hp ((generated_admissible (Modes.hull phases Z)).1 hu))
  apply closure_minimal (t := {x | operator 0 p x = x}) _
    (isClosed_eq (operator 0 p).continuous continuous_id) hx
  rintro _ ⟨c,_,w,h0,hw,rfl⟩
  change operator 0 p (realize 0 (w 1)) = _
  rw [operator_realize]
  exact congrArg (realize 0) (hw.symmetric (by positivity) p (by rw [h0,map_zero])
    (fun t _ => by simp only [drive,map_sum,map_smul,he]) 1 (right_mem_Icc.mpr zero_le_one))

theorem subgroup_obstruction (hu : u ∈ Modes.hull phases Z)
    (hZ : AddSubgroup.closure Z ≠ ⊤) :
    ¬ FamilyControls (fun _ : Unit => representativeField u) := by
  intro h
  obtain ⟨p,hp,j,hj,hm⟩ := proper_period hZ
  have hv := h.terminal_closure (v := phases.cosine j)
    (cosine_divergence j) (zero_mean j).1 (cosine_ne hj)
  have he := fixed_endpoints hp hu hv
  rw [operator_realize] at he
  exact shift_moves hj hm (RealSmoothSobolev.realize_injective 0 he)

/-- No single fixed combination of the four modes has the control
property, regardless of vanishing coefficients or repeated frequencies. -/
theorem no_fixed_pair (hu : u ∈ Modes.hull phases (signedPair k l)) :
    ¬ FamilyControls (fun _ : Unit => representativeField u) := by
  by_cases hd : wedge k l = 0
  · rw [signed_hull,← unsigned_hull] at hu
    apply subgroup_obstruction hu
    rw [ne_eq,pair_unimodular,hd]
    norm_num
  obtain ⟨p,hp⟩ := pair_odd hu hd
  have hk : k ≠ 0 := by
    rintro rfl
    exact hd (by simp [wedge])
  exact no_control (g := fun _ : Unit => u) (fun _ => hp) hk

/-- Fourier support alone suffices. No choice of phase decomposition
or assumption of nonzero amplitudes is required. -/
theorem no_two_pairs (hu : u ∈ solenoidalFields) (hz : physicalMean u = 0)
    (hs : Supported (signedPair k l) (realize 0 u).val) :
    ¬ FamilyControls (fun _ : Unit => representativeField u) := by
  classical
  let _ := (show (signedPair k l).Finite by simp [signedPair]).fintype
  exact no_fixed_pair (mem_hull_of_support hu hz hs)

/-- The two-pair example with independent coefficients from Corollary 6.4
ceases to work for every fixed choice of their ratios. -/
theorem no_fixed_example (a b c d : ℝ) :
    ¬ FamilyControls (fun _ : Unit => representativeField
      (a • phases.cosine (1,0) + b • phases.sine (1,0) +
       c • phases.cosine (1,1) + d • phases.sine (1,1))) := by
  apply no_fixed_pair (k := (1,0)) (l := (1,1))
  let Z := signedPair (1,0) (1,1)
  have hk : ((1,0) : Freq) ∈ Z := by simp [Z,signedPair]
  have hl : ((1,1) : Freq) ∈ Z := by simp [Z,signedPair]
  let E := Modes.hull phases Z
  exact E.add_mem (E.add_mem (E.add_mem (E.smul_mem a (mode_mem hk false))
    (E.smul_mem b (mode_mem hk true))) (E.smul_mem c (mode_mem hl false)))
    (E.smul_mem d (mode_mem hl true))

end HalfTurn
end SingleControl.Theorems
