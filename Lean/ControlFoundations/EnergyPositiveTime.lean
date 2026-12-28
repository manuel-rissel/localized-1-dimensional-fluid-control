module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.ForcedRegularity
public import ControlFoundations.EnergyUniquenessLimit

/-!
# Positive-time regularity of the unique motion

The regular solution obtained by approximation agrees with any weak
energy solution on the full closed time interval. Its Sobolev continuity
and integrability therefore apply to the motion selected by the controls.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.EnergyComparison

open Set MeasureTheory Registry DelayedBounds

attribute [local irreducible] FlowAnalysis.TorusSobolev.HasOrder

variable {ν T : ℝ} {x : L2} {f u w : ℝ → L2} {r : ℕ}

theorem regular_congr (hw : Regular r T w) (he : EqOn w u (Icc 0 T)) :
    Regular r T u := by
  intro b hb
  have he' := he.mono (Icc_subset_Icc_left hb.1.le)
  have hae : w =ᵐ[volume.restrict (Icc b T)] u := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact he' ht
  obtain ⟨⟨v,hc,hv⟩,ha,hi⟩ := hw b hb
  refine ⟨⟨v,hc,fun t ht => (hv t ht).trans (he' ht)⟩,?_,hi.congr ?_⟩
  · filter_upwards [ha,hae] with t ht h
    rwa [← h]
  · filter_upwards [hae] with t h
    rw [h]

/-- On every positive-time interval the energy solution is continuous
in Hᵐ and square integrable in Hᵐ⁺¹, with m = max(2,r). -/
theorem regular (hν : 0 < ν) (hT : 0 < T) (hf : PrescribedForce r T f)
    (hu : Solution ν T x f u) : Regular (max 2 r) T u := by
  have hx : Velocity x := hu.initial ▸ hu.solenoidal 0 ⟨le_rfl,hT.le⟩
  obtain ⟨w,hw,hr⟩ := regular_solution hν hT hf hx
  exact regular_congr hr (unique hν hT hf hw hu)

/-- The controlled solution enjoys the same positive-time regularity. -/
theorem regular_control (hν : 0 < ν) (hT : 0 < T) (hf : PrescribedForce r T f)
    {ω : Set Torus} {g : Fin 2 → C(Torus, Registry.Plane)} (hg : Registry.Profiles ω g)
    {c : Fin 2 → ℝ → ℝ} (hc : Admissible T c)
    (hu : Solution ν T x (totalForce f g c) u) : Regular (max 2 r) T u :=
  regular hν hT (prescribed_total hf hg hc) hu

end ControlFoundations.EnergyComparison
