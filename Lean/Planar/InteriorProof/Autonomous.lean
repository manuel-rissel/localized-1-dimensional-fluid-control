module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.InteriorProof.TransportTangent
public import Planar.InteriorProof.TransportWall
public import Planar.InteriorProof.TransportGroup
public import Planar.InteriorProof.TransportLp

/-!
# The autonomous linearized equation

Construct the vorticity evolution from the complete area-preserving
flow and the bounded inverse-curl correction. The evolution exists
independently of which directions have already been realized.
-/
@[expose] public noncomputable section
namespace Planar.Interior.Transport
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology ContDiff
variable {Ω Γ D : Set Plane} {dom : Domain Ω Γ} {ψ : Plane → ℝ}

theorem pull_exists (dom : Domain Ω Γ) (hs : ContDiff ℝ ∞ ψ)
    (hwall : ∀ x ∈ frontier Ω, ψ x = 0) : Nonempty (Pull Ω ψ) := by
  obtain ⟨g⟩ := Extension.exists_extension dom.bounded.closure ψ hs
  have hm := volume_preserving dom g hs hwall
  obtain ⟨P,h0,hadd,hi,hj,hF,hA⟩ := pullback dom g hm
  exact ⟨⟨g,preserves dom g hs hwall,hm,P,h0,hadd,hi,hj,hF,hA⟩⟩

/-- Classical characteristics with a strongly continuous linearized
group on all L² vorticities. -/
structure Solution (u : tests dom D) where
  m : InteriorMotion Ω D
  tangent : ∀ x ∈ Ω, m.Tangent x (Tests.field u x)
  transport : ∀ f ∈ patchTests Ω Ω, ∀ v, Represents f v →
    ⇑(m.ev.transport f) =ᵐ[volume.restrict Ω] fun x => fderiv ℝ v x (Tests.field u x)
  correction : ∀ f : Scalar Ω,
    ⇑(m.ev.correction f) =ᵐ[volume.restrict Ω] fun x => fderiv ℝ (planarLap (Tests.stream u)) x
      (vectorEquiv.symm (val Ω (reconstruction dom.curl_bijective f) x))

  pull : Pull Ω (Tests.stream u)
  moving : ∀ f t, HasDerivAt (fun r => pull.P (-r) (m.ev.U r f))
    (pull.P (-t) (m.ev.correction (m.ev.U t f))) t

theorem autonomous (u : tests dom D) : Nonempty (Solution u) := by
  obtain ⟨p⟩ := pull_exists dom (Tests.smooth u) (Tests.zero_boundary u)
  obtain ⟨C,hC⟩ := Tests.correction_operator dom (planarLap_smooth (Tests.smooth u))
  obtain ⟨U,h₀,hadd,hj,hd,hmove⟩ := perturb p.P p.zero p.add p.iso p.joint C
  let e : VorticityEvolution Ω D :=
    ⟨U,h₀,hadd,hj,p.A,C,fun f hf => hd f _ (p.deriv_zero f hf),
      p.local_action (Tests.smooth u),fun f _ => local_correction u hC f⟩
  let m : InteriorMotion Ω D :=
    ⟨e,p.g.Φ,fun x _ => p.g.identity x,p.maps,fun t x _ => p.inverse t x,
      fun t => (p.space_smooth t).continuous.continuousOn,
      fun t B _ h => p.carries e rfl t B h⟩
  exact ⟨⟨m,p.initial,p.action,hC,p,hmove⟩⟩

def solution (u : tests dom D) : Solution u := Classical.choice (autonomous u)

def linearized (u : tests dom D) (t : ℝ) :=
  liftEvolution dom (solution u).m.ev t

/-- The constant-path maps are constructed before return stability
is invoked. This relation only records their endpoints and source. -/
def constantRule (dom : Domain Ω Γ) : Returns.Rule (X Ω) :=
  fun a b f U => ∃ (D : Set Plane) (u : tests dom D) (t : ℝ),
    a = u.val ∧ b = u.val ∧ f = Tests.B u u ∧ U = linearized u t

theorem paths (dom : Domain Ω Γ) (D : Set Plane) (R : Returns.Rule (X Ω))
    (h : ∀ a b f U, constantRule dom a b f U → R a b f U) :
    Tests.PhysicalPaths dom D R := by
  intro u
  let p := solution u
  exact ⟨⟨p.m,fun t => h _ _ _ _ ⟨D,u,t,rfl,rfl,rfl,rfl⟩,
    p.tangent,p.transport,fun f _ => p.correction f⟩⟩

end Planar.Interior.Transport
