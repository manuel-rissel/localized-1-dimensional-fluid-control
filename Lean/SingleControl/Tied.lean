module
public import SingleControl.TiedLifts
public import SingleControl.TiedOdd
public import SingleControl.MirrorCriterion

/-! # Reduction of inlet saturation to geometric rigidity of tied arcs -/

@[expose] public noncomputable section
namespace SingleControl.Tied
open Set Filter LocalizedBoundary LocalizedBoundary.Spatial
open Planar.ArcControl SingleControl.Rigidity SingleControl.Separate
open scoped ContDiff Topology

variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p : Densities c} {dom : Domain Ω Γ}

open SingleControl.Cone.Rough SingleControl.Reflection
variable {φ : ℝ → ℝ}

/-- A failure of saturation makes a nonsingleton family with matching
physical data. Every reflection interchanging its arcs as in the global
rigidity lemma is an obstruction for the original signed trace. -/
theorem family_of_failure (dom : Domain Ω Γ) (hφ : Inlet.Trace c φ) (ho : Inlet.Overlap p φ)
    (hn : ¬ LocalSaturation dom p φ) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : Nontrivial ι) (F : Family dom p ι),
      F.RigidConclusion → ¬ NoReflection p φ := by
  obtain ⟨s,h₀,hs⟩ := ho
  let I : SignedRealization.Law p := ⟨φ,hφ,s,left_ne_zero_of_mul hs⟩
  obtain ⟨Z,hz⟩ := harmonic_lift dom p
  obtain ⟨t,B,i,L,v,hι,⟨C⟩⟩ := choose_group dom hz I ⟨s,h₀,hs⟩ hn
  exact ⟨_,inferInstance,hι,C.prepared.family hz,fun hr h => Pattern.contradiction C.prepared hz hr h⟩

/-- The packet, Cauchy and curvature steps are unconditional. Only the
rigidity lemma for such families remains as an input here. -/
theorem saturation (dom : Domain Ω Γ)
    (hR : ∀ (ι : Type) [Fintype ι] [Nontrivial ι] (F : Family dom p ι), F.RigidConclusion)
    (hφ : Inlet.Trace c φ) (ho : Inlet.Overlap p φ) (hn : NoReflection p φ) :
    LocalSaturation dom p φ := by
  by_contra h
  obtain ⟨ι,hι,hι',F,hF⟩ := family_of_failure dom hφ ho h
  exact hF (hR ι F) hn

theorem equivalences_of_rigidity (dom : Domain Ω Γ)
    (hR : ∀ (ι : Type) [Fintype ι] [Nontrivial ι] (F : Family dom p ι), F.RigidConclusion)
    (hφ : Inlet.Trace c φ) (ho : Inlet.Overlap p φ) :
    (NoReflection p φ ↔ LocalSaturation dom p φ) ∧
    (NoReflection p φ ↔ Steering p φ) ∧ (NoReflection p φ ↔ FromRest dom p φ) := by
  have h₁ := saturation dom hR hφ ho
  have h₂ (hn : NoReflection p φ) := (h₁ hn).steering hφ ho
  exact ⟨⟨h₁,fun h => h.noReflection hφ ho⟩,⟨h₂,fun h => h.noReflection dom hφ⟩,
    ⟨fun hn => (h₂ hn).from_rest dom,fun h => h.noReflection hφ⟩⟩

end SingleControl.Tied
