module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.AngularExample.Generated
public import Planar.Multiple.FullCurls

/-! # The one-dimensional viscous complement in Example 6.3 -/

@[expose] public noncomputable section
namespace Planar.Interior.AngularExample
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane}
set_option maxHeartbeats 1500000

open Passage
variable {dom : Domain Ω Γ} {Y P Q : Motion Ω} {s t a b S ε δ : ℝ}
  {v u z w : X Ω} {D V W : Data Ω} {E : Submodule ℝ (X Ω)}

open WallEvolution
local notation "μ" => volume.restrict Ω
variable {o : Plane} {R c r : ℝ} {p : Four}

variable {ι : Type} [Fintype ι] {F : ι → X Ω}

/-- For a locally saturating family the velocity space of available increments is
exactly the kernel of circulation. -/
theorem space_iff (hw : ∀ i, curl Ω (F i) ∈ TestSpace Ω)
    (hl : LocallySaturating dom (range F)) (v : X Ω) :
    v ∈ Multiple.space dom F ↔ circulation v = 0 := by
  have h := Multiple.curls_full dom (DiskControl.every_direction dom (obstruction hw hl))
  have he : circulation v = Multiple.integral dom (curl Ω v) :=
    (Multiple.integral_eq dom _).symm
  rw [he]
  change _ ↔ curl Ω v ∈ (Multiple.integral dom).ker
  rw [← h]
  refine ⟨fun hv => ⟨v,hv,rfl⟩,?_⟩
  rintro ⟨u,hu,he⟩
  exact dom.curl_bijective.injective he ▸ hu

theorem space_stable (hw : ∀ i, curl Ω (F i) ∈ TestSpace Ω)
    (hl : LocallySaturating dom (range F)) :
    Returns.Stable (rule dom) (Multiple.space dom F) := by
  intro x y f U h _ _ _ v hv
  exact (space_iff hw hl _).mpr ((mass_conserved h v).trans ((space_iff hw hl _).mp hv))

def one (w : X Ω) : Unit → X Ω := fun _ => w

theorem one_space (hw : curl Ω w ∈ TestSpace Ω) (hl : LocallySaturating dom {w}) (v : X Ω) :
    v ∈ Multiple.space dom (one w) ↔ circulation v = 0 := by
  apply space_iff (F := one w) (fun _ => hw)
  exact (show range (one w) = {w} from range_const).symm ▸ hl

/-- The missing coordinate is recovered by the normalized viscous
direction V₁. The splitting supplies both the sum and its uniqueness. -/
theorem decomposition (ho : diskAt Ω o) (hl : LocallySaturating dom {w})
    (hw : curl Ω w ∈ TestSpace Ω) (h₀ : circulation w = 0) (hm : moment o w = 0)
    (hz : circulation z = 0) (hn : moment o z = 1) :
    z ∈ Multiple.space dom (one w) ∧
    Multiple.space dom (one w) = generated dom {w} ⊔ ℝ ∙ z ∧
    Disjoint (generated dom {w}) (ℝ ∙ z) ∧
    ∀ v ∈ Multiple.space dom (one w), ∀ a : ℝ, v - a • z ∈ generated dom {w} ↔ a = moment o v := by
  have hmem := mem_generated_iff ho hl h₀ hm
  have hv := (one_space hw hl z).mpr hz
  have hp (x : X Ω) (hx : x ∈ Multiple.space dom (one w)) (a : ℝ) :
      x - a • z ∈ generated dom {w} ↔ a = moment o x := by
    have hc := (one_space hw hl x).mp hx
    rw [hmem,← mass_identity dom,← inertia_identity dom,map_sub,map_sub,map_smul,map_smul,
      mass_identity,mass_identity,inertia_identity,inertia_identity,hc,hz,hn,
      smul_eq_mul,smul_eq_mul,mul_zero,mul_one,sub_zero,and_iff_right rfl,sub_eq_zero,eq_comm]
  refine ⟨hv,le_antisymm ?_ (sup_le ?_ (Submodule.span_le.mpr (singleton_subset_iff.mpr hv))),?_,hp⟩
  · intro x hx
    exact Submodule.mem_sup.mpr ⟨_,(hp x hx (moment o x)).mpr rfl,_,Submodule.mem_span_singleton.mpr
      ⟨moment o x,rfl⟩,sub_add_cancel _ _⟩
  · exact fun x hx => (one_space hw hl _).mpr ((hmem x).mp hx).1
  · rw [Submodule.disjoint_def]
    intro x hx h
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp h
    have he := ((hmem _).mp hx).2
    rw [← inertia_identity dom,map_smul,inertia_identity,hn,smul_eq_mul,mul_one] at he
    rw [he,zero_smul]

theorem viscous_direction (dom : Domain Ω Γ) (ho : diskAt Ω o) :
    ∃ U V Z : Data Ω, DiskControl.Chain dom o U V Z ∧
      ∃ z : X Ω, z = (moment o (state dom V))⁻¹ • state dom V ∧
        circulation z = 0 ∧ moment o z = 1 := by
  obtain ⟨U,V,Z,h⟩ := DiskControl.chain dom ho
  refine ⟨U,V,Z,h,_,rfl,?_,?_⟩
  · rw [← mass_identity dom,map_smul,mass_identity,h.mass,smul_zero]
  · rw [← inertia_identity dom,map_smul,inertia_identity,smul_eq_mul,inv_mul_cancel₀ (h.nonzero _)]

end Planar.Interior.AngularExample
