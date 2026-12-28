module
public import SingleControl.FreeEvolutionFamily
public import SingleControl.FreeEvolutionSmoothing

/-! # Free evolution in the bounded domain

The energy and strong topologies are both included, with independent
variation of positive viscosity, force, initial state and time parameters.
The positive delay map is provided by smoothing. -/

@[expose] public noncomputable section
namespace SingleControl.FreeEvolution
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace
open Planar.FreeControl
open SingleControl.Reset (Drive)
variable {Ω Γ : Set Plane} {ν T R d s t b l L K : ℝ}
  {x y : H Ω} {F G : ℝ → H Ω}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {P : Type} [TopologicalSpace P] {ι : E →L[ℝ] H Ω}

variable {S : ℝ → ℝ → Parameters Ω E l L T → E}

/-- Read the full time history as a continuous function of the data,
with its initial value, variational solution, uniqueness and delayed curl. -/
theorem Evolves.histories (h : Evolves ι l L T S)
    (dom : Domain Ω Γ) (hl : 0 < l) (hs : 0 ≤ s) (hst : s < T) :
    ∃ U : C(Parameters Ω E l L T,C(Icc s T,E)), ∀ p,
      U p ⟨s,left_mem_Icc.mpr hst.le⟩ = p.1 ∧
      ∀ F : ℝ → H Ω, ⇑p.2.2 =ᵐ[τ] F →
      ∃ a : EnergyVelocity Ω p.2.1.val (T-s) (ι p.1) (fun r => F (s+r)),
        RegularAfter a ∧
        (∀ t : Icc s T, ι (U p t) = a.U (t.val-s)) ∧
        ∀ q : EnergyVelocity Ω p.2.1.val (T-s) (ι p.1) (fun r => F (s+r)),
          EqOn a.U q.U (Icc 0 (T-s)) ∧ a.w =ᵐ[volume.restrict (Icc 0 (T-s))] q.w := by
  let P := Parameters Ω E l L T
  let V : C(P × Icc s T,E) := ⟨fun z => S z.2.val s z.1,
    h.continuous.comp (continuous_const.prodMk
      ((continuous_subtype_val.comp continuous_snd).prodMk continuous_fst))⟩
  refine ⟨V.curry,fun p => ⟨h.initial s ⟨hs,hst.le⟩ p,?_⟩⟩
  intro F hF
  have hf := Planar.FreeControl.shift ((Lp.memLp p.2.2).ae_eq hF) hs (le_refl T)
  have hν := hl.trans_le p.2.1.property.1
  obtain ⟨a,ha⟩ := h.flow s T hs hst.le le_rfl p F hF
  refine ⟨a,regular_after dom hν hf a,?_,fun q => a.unique q dom hν hf⟩
  intro t
  change ι (S t.val s p) = a.U (t.val-s)
  simpa only [add_sub_cancel] using ha (t.val-s)
    ⟨sub_nonneg.mpr t.property.1,sub_le_sub_right t.property.2 s⟩

/-- Both clauses of the two-time assertion, uniformly on independent
compact sets of initial velocities and forces and the whole positive
viscosity interval. The two maps are defined by the same equation. -/
theorem joint_evolution (dom : Domain Ω Γ) (hT : 0 < T) (hl : 0 < l) (hL : l ≤ L) :
    (∃ S, Evolves (Solenoidal Ω).subtypeL l L T S ∧ Diagonal S) ∧
      ∃ S, Evolves (val Ω) l L T S ∧ Diagonal S := by
  have hR := mul_pos (hl.trans_le hL) hT
  obtain ⟨A,hA⟩ := (unit_energy dom hR).evolution
    (fun _ _ h => Subtype.ext h) hT hl hL
  obtain ⟨B,hB⟩ := (unit_strong dom hR).evolution (val_injective dom.isOpen) hT hl hL
  exact ⟨⟨A,hA,hA.diagonal⟩,⟨B,hB,hB.diagonal⟩⟩

/-- Agreement at every positive time on the intersection of the phases. -/
theorem consistent (dom : Domain Ω Γ) (hl : 0 < l)
    {A : ℝ → ℝ → Parameters Ω (Energy Ω) l L T → Energy Ω}
    {B : ℝ → ℝ → Parameters Ω (X Ω) l L T → X Ω}
    (ha : Evolves (Solenoidal Ω).subtypeL l L T A) (hb : Evolves (val Ω) l L T B)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) (v : X Ω) (ν : Icc l L) (f : Drive Ω T) :
    (A t s (Free.tangent v,ν,f)).val = val Ω (B t s (v,ν,f)) := by
  obtain ⟨u,hu⟩ := ha.flow s t hs hst ht (Free.tangent v,ν,f) f EventuallyEq.rfl
  obtain ⟨w,hw⟩ := hb.flow s t hs hst ht (v,ν,f) f EventuallyEq.rfl
  have hd := right_mem_Icc.mpr (sub_nonneg.mpr hst)
  have he := (u.unique w dom (hl.trans_le ν.property.1)
    (Planar.FreeControl.shift (Lp.memLp f) hs ht)).1 hd
  change (Solenoidal Ω).subtypeL (A t s (Free.tangent v,ν,f)) = val Ω (B t s (v,ν,f))
  simpa only [add_sub_cancel] using (hu _ hd).trans (he.trans (hw _ hd).symm)

end SingleControl.FreeEvolution
