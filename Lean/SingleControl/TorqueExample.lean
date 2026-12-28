module
public import SingleControl.TorqueProfile
public import SingleControl.TorqueKernel

/-! # Direct sums for both force rules and both return spaces -/
@[expose] public noncomputable section
namespace SingleControl.Torque
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar Planar.Interior Passage Shifts WallEvolution AngularExample Dependency TwoDisk
open FlowAnalysis.Cutoff (seedCoefficient seedCoefficient_contDiff seedCoefficient_pos
  seedCoefficient_nonneg seedCoefficient_zero)
open scoped InnerProductSpace ContDiff Topology
variable {Ω Γ : Set Plane} {dom : Domain Ω Γ} {a : ℝ} {z o : Plane} {w : X Ω}
local notation "μ" => volume.restrict Ω

open Energy

theorem direct {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (E S : Submodule ℝ V) (m : V →L[ℝ] ℝ) (v : V) (hv : v ∈ S) (hm : m v = 1)
    (he : E = S ⊓ m.ker) : S = E ⊔ ℝ ∙ v ∧ Disjoint E (ℝ ∙ v) := by
  subst E
  constructor
  · refine le_antisymm (fun x hx => ?_) (sup_le inf_le_left
      (Submodule.span_le.mpr (singleton_subset_iff.mpr hv)))
    refine Submodule.mem_sup.mpr ⟨x - m x • v,⟨S.sub_mem hx (S.smul_mem _ hv),?_⟩,
      _,Submodule.mem_span_singleton.mpr ⟨m x,rfl⟩,sub_add_cancel _ _⟩
    change m (x - m x • v) = 0
    rw [map_sub,map_smul,hm,smul_eq_mul,mul_one,sub_self]
  · rw [Submodule.disjoint_def]
    intro x hx h
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp h
    have he : m (c • v) = 0 := hx.2
    rw [map_smul,hm,smul_eq_mul,mul_one] at he
    rw [he,zero_smul]

/-- Both complements are spanned by the same normalized viscous direction.
The two choices of the return rule are independent. -/
theorem zero_moment_example (dom : Domain Ω Γ) (ho : diskAt Ω o)
    (ha : 0 < a) (hi : disk z (3*a) ⊆ Ω) :
    ∃ w : X Ω, ⇑(val Ω w) =ᵐ[μ] vectorEquiv ∘ balancedField a z o ∧
      LocallySaturating dom {w} ∧ circulation w = 0 ∧ moment o w = 0 ∧
      SingleControl.Interior.Controls Ω (val Ω w) ∧
      ∃ U V Z : Data Ω, DiskControl.Chain dom o U V Z ∧
      ∃ v : X Ω, v = (moment o (state dom V))⁻¹ • state dom V ∧
        circulation v = 0 ∧ moment o v = 1 ∧
        ∀ k₀ k₁ : Forcing,
          let E₀ := space dom (energy Ω) k₀ {w}
          let E₁ := space dom (identity Ω) k₁ {w}
          E₀ = (angular dom).ker ∧ E₁ = (observe dom mass).ker ⊓ (observe dom (inertia o)).ker ∧
          (⊤ = E₀ ⊔ ℝ ∙ energy Ω v ∧ Disjoint E₀ (ℝ ∙ energy Ω v)) ∧
          (observe dom mass).ker = E₁ ⊔ ℝ ∙ v ∧ Disjoint E₁ (ℝ ∙ v) := by
  obtain ⟨w,hw,hs,hc,hm,hu⟩ := profile dom ha hi o
  obtain ⟨U,V,Z,hz,v,hv,h₁,h₂⟩ := viscous_direction dom ho
  refine ⟨w,hw,hs,hc,hm,hu,U,V,Z,hz,v,hv,h₁,h₂,?_⟩
  intro k₀ k₁
  have ha₀ := energy_kernel ho hs hc hm k₀
  have ha₁ := strong_kernel ho hs hc hm k₁
  exact ⟨ha₀,ha₁,direct _ ⊤ (angular dom) (energy Ω v) Submodule.mem_top
    ((angular_eq dom ho h₁).trans h₂) (by rw [top_inf_eq]; exact ha₀),
    direct _ (observe dom mass).ker (observe dom (inertia o)) v
      ((mass_identity dom v).trans h₁) ((inertia_identity dom o v).trans h₂) ha₁⟩

end SingleControl.Torque

