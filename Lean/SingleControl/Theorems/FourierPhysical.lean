module
public import SingleControl.Theorems.FourierPairs
public import SingleControl.PeriodicExtraModes

/-! # The fixed-profile obstruction in the physical Fourier coefficients

No representation of the input by phases is assumed. Weak solenoidality
and finite Fourier support suffice to recover the real harmonic span.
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
open ControlFoundations.Registry (L2 Velocity mean coeff toL2)
open ControlFoundations.PhysicalObservations (weaklySolenoidal_period toL2_representativeField)
open RealSobolevDensity (smoothApproximation_tendsto)
open TorusSobolev (Sobolev projection)
open WeakSolenoidalCharacterization (sobolev_projection_eq_self_iff)
open SingleControl.PeriodicExtra (zeroth)

variable {Z : Set Freq} {u : L2}

private theorem support_pullback (hs : ∀ j ∉ Z, coeff u j = 0) :
    Supported Z (PeriodL2.pullback period_pos u) := by
  intro j hj
  refine (PeriodL2.coefficient_pullback period_pos u j).symm.trans ?_
  ext i
  have h : SobolevNorm.frequency (pair j) = j := by
    funext a
    fin_cases a <;> rfl
  have he := SobolevNorm.coefficient_eq u (pair j) i
  rw [h,hs _ hj] at he
  exact he

/-- For a finite set of modes the projected approximations lie in a
finite-dimensional closed space, so the original L² class is in it. -/
theorem physical_hull [Fintype Z] (hu : Velocity u) (hz : mean u = 0)
    (hs : ∀ j ∉ Z, coeff u j = 0) :
    ∃ v ∈ Modes.hull phases Z, toL2 (representativeField v) = u := by
  let U : Sobolev ((0:ℕ):ℝ) := ⟨PeriodL2.pullback period_pos u,
    (SobolevNorm.memHs_iff_subspace 0 u).mp (SobolevNorm.memHs_zero u)⟩
  have hr : TorusReal.IsReal U.val := (PeriodL2.isReal_pullback_iff period_pos u).mpr hu.1
  have hd : TorusWeakDivergence.IsWeaklySolenoidal U.val :=
    (PeriodWeakDivergence.isWeaklySolenoidal_pullback_iff period_pos u).mpr
      (weaklySolenoidal_period hu.2)
  have hm : TorusFourier.mean U.val = 0 := by
    change TorusFourier.mean (PeriodL2.pullback period_pos u) = 0
    refine (PeriodL2.mean_pullback period_pos u).symm.trans ?_
    ext i
    exact congrFun hz i
  have ht := ((projection ((0:ℕ):ℝ)).continuous.tendsto _).comp
    (smoothApproximation_tendsto 0 U hr)
  rw [(sobolev_projection_eq_self_iff _ U).mpr hd] at ht
  have he : U ∈ (Modes.hull phases Z).map (realize 0) := by
    apply (hull_closed 0).mem_of_tendsto ht
    exact Eventually.of_forall fun S => ⟨_,project_approximation (support_pullback hs) hm S,
      PhysicalMeanZeroDensity.realize_lerayField 0 _⟩
  obtain ⟨w,hw,heq⟩ := he
  refine ⟨period⁻¹ • w,Submodule.smul_mem _ _ hw,?_⟩
  apply (PeriodL2.pullback period_pos).injective
  rw [toL2_representativeField,PhysicalObservations.physical,PeriodL2.pullback_smooth period_pos _ 0,
    PeriodFourier.realize_rescale,map_smul,smul_inv_smul₀ period_pos.ne',heq]

variable {W : C(Registry.Torus,Registry.Plane)} {k l : Freq}

/-- One fixed continuous profile with Fourier support in at most two
frequency pairs cannot satisfy the periodic control conclusion. -/
theorem no_two_pairs_physical (hu : Velocity (toL2 W)) (hz : mean (toL2 W) = 0)
    (hs : ∀ j ∉ signedPair k l, coeff (toL2 W) j = 0) :
    ¬ FamilyControls (fun _ : Unit => W) := by
  classical
  let _ := (show (signedPair k l).Finite by simp [signedPair]).fintype
  obtain ⟨w,hw,he⟩ := physical_hull hu hz hs
  intro h
  apply no_fixed_pair hw
  intro ν T ε hν hT hε r n hn f hf hr x hx v hv U hU G hG hD
  obtain ⟨c,hc,u,hsol,hy⟩ := h ν T ε hν hT hε r n hn f hf hr x hx v hv U hU G hG hD
  refine ⟨c,hc,u,?_,hy⟩
  have htotal : Planar.FiniteControls.total f (fun _ : Unit => representativeField w) c =
      Planar.FiniteControls.total f (fun _ : Unit => W) c := by
    funext t
    simp only [Planar.FiniteControls.total,he]
  rw [htotal]
  exact hsol

/-- At least three distinct nonzero frequency pairs are necessary.
This statement applies to physical coefficients, with no finiteness
assumption on the rest of the spectrum. -/
theorem three_frequency_pairs (hu : Velocity (toL2 W)) (hz : mean (toL2 W) = 0)
    (hc : FamilyControls (fun _ : Unit => W)) :
    ∃ k l m : Freq, k ≠ 0 ∧ l ≠ 0 ∧ m ≠ 0 ∧
      l ≠ k ∧ l ≠ -k ∧ m ≠ k ∧ m ≠ -k ∧ m ≠ l ∧ m ≠ -l ∧
      coeff (toL2 W) k ≠ 0 ∧ coeff (toL2 W) l ≠ 0 ∧ coeff (toL2 W) m ≠ 0 := by
  have outside (a b : Freq) : ∃ j ∉ signedPair a b, coeff (toL2 W) j ≠ 0 := by
    by_contra! h
    exact no_two_pairs_physical hu hz h hc
  obtain ⟨k,hk,ck⟩ := outside 0 0
  obtain ⟨l,hl,cl⟩ := outside k 0
  obtain ⟨m,hm,cm⟩ := outside k l
  have hn : m ≠ 0 := fun h => cm (by rw [h,zeroth,hz])
  simp only [signedPair,mem_insert_iff,mem_singleton_iff,not_or] at hk hl hm
  exact ⟨k,l,m,hk.1,hl.2.2.1,hn,hl.1,hl.2.1,hm.1,hm.2.1,hm.2.2.1,hm.2.2.2,ck,cl,cm⟩

end HalfTurn
end SingleControl.Theorems
