module
public import SingleControl.Theorems.ConstantTorus

/-! # Local sources and finite scalar codimension from stationary invariance -/

@[expose] public noncomputable section
namespace SingleControl.Stationary.Periodic
open Set FlowAnalysis ControlFoundations Planar.FourierControl Planar.TorusCriterion
open RealSmoothSobolev (SmoothField realize)
open PhysicalMean (physicalMean)
open PhysicalObservations (strong)
open TorusSobolev (Sobolev)
open LocalTorusForcing (toTorus)
open SmoothCurlSeparation (lifted realize_mem_lifted closed_lifted preserves_lifted)
open AdjointScalar (scalars curl)
open ForcedGeometry
open SingleControl.Counting
attribute [local irreducible] TorusSobolev.HasOrder
local notation "P" => (ℝ × ℝ)

variable {m : ℕ} {A : Submodule ℝ (Sobolev (m:ℝ))}

/-- The projected local sources follow from interactions of two translated
compact vortices in the initial disk and the stationary rule. -/
theorem Mix.sources (h : Mix m A) (hm : m ≤ 1) (hA : A ≤ (strong m).topologicalClosure)
    (hc : IsClosed (A : Set (Sobolev (m:ℝ)))) (hl : Energy.Torus.Local m A) :
    ∃ O, IsOpen O ∧ O.Nonempty ∧ SmoothFamily.LocalForcingAvailable 1 (lifted A hm) O := by
  have hi := h.lift_mixed hm hA hc
  have hr : Rules (m := 1) (lifted A hm) := by
    refine ⟨closed_lifted hc hm,?_,?_⟩
    · intro u v hu hv h0 _ ha hb
      exact hi u v hu hv (h0.symm ▸ (lifted A hm).zero_mem) ha hb
    intro u W hu h0 _ ha hb
    exact preserves_lifted (h.preserves hA) hm u W hu ((h0 1).symm ▸ (lifted A hm).zero_mem) ha hb
  obtain ⟨z,r,hp,_,hlocal⟩ := hl
  obtain ⟨a,ha,hs,hsub⟩ := nested z hp
  have hpairs : ScalarForcing.LensPairs (m := 1) (pull z (lifted A hm)) ha :=
    pairs ha fun u hu hu' => (realize_mem_lifted hm _).mpr (hlocal u hu (hu'.trans hsub))
  have hloc := ScalarForcing.local_forcing_of_pairs (hr.pullback z) (hi.pullback z) ha hs hpairs
  let V := toTorus '' ScalarForcing.Disk.region a
  have ho : IsOpen V :=
    PeriodicFlowTorus.toTorus_isOpenQuotientMap.isOpenMap _ (ScalarForcing.Disk.isOpen_region a)
  have hn : V.Nonempty := ⟨_,_,ScalarForcing.Disk.zero_mem ha,rfl⟩
  obtain ⟨q,hq⟩ := hn
  exact ⟨(fun x => x - toTorus z) ⁻¹' V,ho.preimage (continuous_id.sub continuous_const),
    ⟨q + toTorus z,by simpa only [mem_preimage,add_sub_cancel_right] using hq⟩,
    translated_local z hloc⟩

/-- Transport of scalar classes by the adjoint equation uses the autonomous
maps and their rescalings only. -/
theorem Mix.transport (h : Mix m A) (hm : m ≤ 1) (hA : A ≤ (strong m).topologicalClosure)
    (hc : IsClosed (A : Set (Sobolev (m:ℝ)))) (hl : Energy.Torus.Local m A) :
    let M := periodicVorticities hm A
    ∃ d : P →ₗ[ℝ] scalars, ∀ F : SmoothField,
      M.mkQ (smoothImage (curl F)) = M.mkQ (smoothImage (d (physicalMean F))) := by
  have hc' := closed_lifted hc hm
  have he := realize_mem_lifted (A := A) hm
  have hz (v : SmoothField) (hv : realize 1 v ∈ lifted A hm) := mean hA ((he v).mp hv)
  obtain ⟨O,ho,hn,hlocal⟩ := h.sources hm hA hc hl
  let d := NormalizedLocalizedBump.ofOpen ho hn
  refine ⟨curl.comp (AdjointMean.bump d),fun F => ?_⟩
  apply (Submodule.Quotient.eq (periodicVorticities hm A)).mpr
  rw [← map_sub,periodic_smooth,← he]
  apply (Separation.mem_iff_all_annihilators_vanish _ hc' _).mpr
  intro L hL
  rw [map_sub,map_sub,map_sub,sub_eq_zero]
  exact AdjointPropagation.constant_derivative hc' (preserves_lifted (h.preserves hA) hm)
    hz ho hn hlocal d L hL F

theorem Mix.rank (h : Mix m A) (hm : m ≤ 1) (hA : A ≤ (strong m).topologicalClosure)
    (hc : IsClosed (A : Set (Sobolev (m:ℝ)))) (hl : Energy.Torus.Local m A) :
    let M := periodicVorticities hm A
    Module.Finite ℝ (periodicL2 ⧸ M) ∧ Module.finrank ℝ (periodicL2 ⧸ M) ≤ 2 := by
  obtain ⟨d,ht⟩ := h.transport hm hA hc hl
  exact rank_of_transport hm hc d ht

end SingleControl.Stationary.Periodic
