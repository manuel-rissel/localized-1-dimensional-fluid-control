module
public import SingleControl.Theorems.VortexChart
public import SingleControl.EnergyTorus

/-! # The same half-turn in the periodic H¹ space -/

@[expose] public noncomputable section
namespace SingleControl.Theorems.Vortex
open Set FlowAnalysis ControlFoundations Planar.TorusCriterion
open Planar.FourierControl (generated generated_admissible)
open RealSmoothSobolev (SmoothField realize realize_injective)
open Planar.Dependency Planar.Interior.Shifts Planar.Interior.TwoDisk
attribute [local irreducible] TorusSobolev.HasOrder
local notation "P" => (ℝ × ℝ)

variable {Ω : Set P} {u v : P → P} {U V : SmoothField} {a : ℝ} {z : P}

theorem periodic_independent (hu : Supported Ω u) (hv : Supported Ω v)
    (hi : LinearIndependent ℝ ![u,v]) (hw : Represents Ω u U) (hd : Represents Ω v V) :
    LinearIndependent ℝ ![realize 1 U,realize 1 V] := by
  obtain ⟨hn,he⟩ := linearIndependent_fin2.mp hi
  apply linearIndependent_fin2.mpr
  constructor
  · intro e
    change realize 1 V = 0 at e
    have hz : V = 0 := realize_injective 1 (e.trans (map_zero _).symm)
    apply hn
    apply zero_of_vanish hv
    rw [hz] at hd
    exact hd.eq.symm
  · intro t e
    change t • realize 1 V = realize 1 U at e
    have h : t • V = U := realize_injective 1 ((map_smul _ _ _).trans e)
    have h' := hd.smul t
    rw [h] at h'
    exact he t (extend_eq (hv.smul t) hu (h'.eq.symm.trans hw.eq))

/-- The periodic profile in its unit chart. Its half-turn and the
difference belong to the constant-force space of one generator. -/
theorem torus (ha : 0 < a) (ho : Flat (disk z (3*a))) :
    let W := ScalarForcing.repeated z ha 0
    let E := Energy.Torus.space 1 .constant (ℝ ∙ W)
    ∃ Wπ : SmoothField,
      Represents (disk z (3*a)) (moveChart z (turned (cellOuter a) (cellMiddle a) (seed a))) Wπ ∧
      Represents (disk z (3*a)) (moveChart z (increment (cellMiddle a) (seed a))) (Wπ-W) ∧
      realize 1 Wπ ∈ E ∧ realize 1 (Wπ-W) ∈ E ∧
      realize 1 (Wπ-W) ≠ 0 ∧ LinearIndependent ℝ ![realize 1 W,realize 1 (Wπ-W)] := by
  intro W E
  have h := cell_setup ha
  have hi := Subset.rfl (s := disk z (3*a))
  obtain ⟨hu,hv⟩ := shifted_supported h hi
  have hw : wrap hu = W := Subtype.ext (repeated_cell z ha).symm
  have hU := ho.rep hu
  rw [hw] at hU
  have hE : E = generated (ℝ ∙ W) := Energy.Torus.constant_one _
  obtain ⟨hle,hc,hr⟩ := generated_admissible (ℝ ∙ W)
  have hm := hU.mem.mpr (show realize 1 W ∈ generated (ℝ ∙ W) from
    hle (Submodule.mem_span_singleton_self W))
  obtain ⟨⟨Wπ,hπ,hπm⟩,_⟩ := shifted_mem h hi (chart_rotates ho hc hr) hm
  have hd := hπ.sub hU
  rw [← map_sub,difference] at hd
  have hl := periodic_independent hu hv (shifted_independent z (independent h)) hU hd
  rw [hE]
  refine ⟨Wπ,hπ,hd,hπm,?_,(linearIndependent_fin2.mp hl).1,hl⟩
  rw [map_sub]
  exact (generated (ℝ ∙ W)).sub_mem hπm (hU.mem.mp hm)

end SingleControl.Theorems.Vortex
