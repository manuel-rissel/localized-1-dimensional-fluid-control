module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.AngularExample.Balanced

/-! # One independent angular direction from viscosity -/

@[expose] public noncomputable section
namespace Planar.Interior.AngularExample
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane}
set_option maxHeartbeats 1500000

open Passage Shifts TwoDisk
open FlowAnalysis.Cutoff (seedCoefficient seedCoefficient_contDiff seedCoefficient_pos
  seedCoefficient_nonneg seedCoefficient_zero)
open Profile (atCentre angular coreCut)
open ControlFoundations.RadialCutoffs (χ_one χ_zero)
open WallEvolution
local notation "χ" => Complex.equivRealProdCLM
local notation "ℭ" => Complex.equivRealProdCLM.symm
local notation "μ" => volume.restrict Ω
variable {a b B R r σ : ℝ} {o x y z : Plane} {O : Set Plane}
  {g : ℝ → ℝ} {u v : Plane → Plane}

open FlowAnalysis.GlobalVectorCalculus
  (planarCurl planarCurl_contDiff planarCurl_tsupport_subset)

/-- Control with one signed composite profile. The disk centre `o` is
independent of the origin of the three rotating fields. -/
theorem balanced_control (dom : Domain Ω Γ) (ha : 0 < a)
    (hi : disk 0 (3*a) ⊆ Ω) (h : Placement a σ x y) (o : Plane) :
    ∃ w : X Ω, ⇑(val Ω w) =ᵐ[μ] vectorEquiv ∘ balanced a σ o x y ∧
      LocallySaturating dom {w} ∧ curl Ω w ∈ TestSpace Ω ∧
      circulation w = 0 ∧ moment o w = 0 ∧ Observes (val Ω w) := by
  have H := (h.balanced_setup ha o).mono hi
  have hs : Supported Ω (balanced a σ o x y) := H.whole
  obtain ⟨w,he,hc⟩ := hs.jet dom
  have hw : balanced a σ o x y ∈ wall (generated dom {w}) :=
    ⟨w,Returns.contains (rule dom) {w} (mem_singleton w),he⟩
  have hl : LocallySaturating dom {w} := H.local_wall (Returns.closed (rule dom) {w})
    (Returns.stable (rule dom) {w}) hw
  have ht : curl Ω w ∈ TestSpace Ω := by
    have h' := (planarCurl_tsupport_subset _).trans hs.inside
    exact ⟨planarCurl _,planarCurl_contDiff hs.smooth,compact_of_inside dom h',h',hc.symm⟩
  have hj := jet_moments dom hs he
  exact ⟨w,he,hl,ht,hj.1,(hj.2 o).trans (h.balance ha o),single_observes dom ht hl⟩

/-- Example 6.3. The generated subspace is the simultaneous zero set
of the two moments. The unit angular coordinate in its direct complement
comes from the Laplacian chain of the zero-circulation range theorem. -/
theorem angular_moment_example (dom : Domain Ω Γ) (ho : diskAt Ω o)
    (ha : 0 < a) (hi : disk 0 (3*a) ⊆ Ω) (h : Placement a σ x y) :
    ∃ w : X Ω, ⇑(val Ω w) =ᵐ[μ] vectorEquiv ∘ balanced a σ o x y ∧
      LocallySaturating dom {w} ∧ moment o w = 0 ∧ Observes (val Ω w) ∧
      (∀ v, v ∈ generated dom {w} ↔ circulation v = 0 ∧ moment o v = 0) ∧
      (∀ v, v ∈ Multiple.space dom (one w) ↔ circulation v = 0) ∧
      ∃ U V Z : Data Ω, DiskControl.Chain dom o U V Z ∧
        ∃ z : X Ω, z = (moment o (state dom V))⁻¹ • state dom V ∧
          moment o z = 1 ∧ z ∈ Multiple.space dom (one w) ∧
          Multiple.space dom (one w) = generated dom {w} ⊔ ℝ ∙ z ∧
          Disjoint (generated dom {w}) (ℝ ∙ z) ∧
          ∀ v ∈ Multiple.space dom (one w), ∀ d : ℝ,
            v - d • z ∈ generated dom {w} ↔ d = moment o v := by
  obtain ⟨w,he,hl,ht,h₀,hm,hobs⟩ := balanced_control dom ha hi h o
  obtain ⟨U,V,Z,hchain,z,hz,hc,hn⟩ := viscous_direction dom ho
  exact ⟨w,he,hl,hm,hobs,mem_generated_iff ho hl h₀ hm,one_space ht hl,
    U,V,Z,hchain,z,hz,hn,decomposition ho hl ht h₀ hm hc hn⟩

end Planar.Interior.AngularExample
