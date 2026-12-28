module
public import Boundary.Dirichlet
public import Boundary.WeakLaplacian
public import Boundary.Main

/-!
# The regularity step in the stream-function construction

Existence, uniqueness and compactness in the Dirichlet energy space hold
on bounded open sets. For a smooth domain, the remaining regularity input
says only that the weak gradient has first derivatives in L². Rotation
then gives the inverse curl and factors the velocity embedding through
the compact operator from the variational problem.
-/
@[expose] public section
noncomputable section
namespace LocalizedBoundary.Spatial
open Set MeasureTheory Filter
variable {Ω : Set Plane}

theorem DirichletGraph.zeroTrace {ψ : Scalar Ω} {G : H Ω} (h : DirichletGraph ψ G) :
    ZeroTraceGradient ψ G := by
  obtain ⟨q,hq,hd⟩ := h
  refine ZeroTraceGradient.limit hq hd ?_
  intro n
  obtain ⟨hs,hk,hu,he⟩ := representative_represents (q n)
  exact gradient_zeroTrace _ hs hk hu _ he

def H2Regularity (Ω : Set Plane) : Prop :=
  ∀ (ω ψ : Scalar Ω) (G : H Ω), WeakPoisson ω ψ G → ∃ V : H1 Ω, V.val 0 = G

theorem regular_poisson (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hr : H2Regularity Ω) :
    ∃ B : Scalar Ω →L[ℝ] H Ω, IsCompactOperator B ∧
      ∀ ω, ∃ (ψ : Scalar Ω) (V : H1 Ω), V.val 0 = B ω ∧ ZeroTraceGradient ψ (V.val 0) ∧
        ∀ᵐ x ∂volume.restrict Ω, V.val 1 x 0 + V.val 2 x 1 = ω x := by
  obtain ⟨B,hk,hs⟩ := weak_poisson_compact ho hb
  refine ⟨B,hk,fun ω => ?_⟩
  obtain ⟨ψ,hw⟩ := hs ω
  obtain ⟨V,hV⟩ := hr _ _ _ hw
  refine ⟨ψ,V,hV,hV.symm ▸ hw.graph.zeroTrace,laplacian_ae ho V ω ?_⟩
  rw [hV]
  exact hw.test

theorem elliptic_of_regular (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : ∀ u : X Ω, curl Ω u = 0 → GradientLimit Ω (val Ω u))
    (hr : H2Regularity Ω) : Elliptic Ω := by
  obtain ⟨B,hk,hs⟩ := regular_poisson ho hb hr
  have hp : DirichletPoisson Ω := by
    intro ω
    obtain ⟨ψ,V,_,h⟩ := hs ω
    exact ⟨ψ,V,h⟩
  have hc := curl_bijective ho hg hp
  refine ⟨hg,hp,?_⟩
  have eq : val Ω = (turnField Ω).comp (B.comp (curl Ω)) := by
    ext1 u
    obtain ⟨ψ,G,he,hG,hΔ⟩ := hs (curl Ω u)
    let z : X Ω := ⟨turnJet G.val, turnJet_mem G.property, hG.tangent⟩
    have hz : curl Ω z = curl Ω u := by
      apply Lp.ext
      filter_upwards [curlJet_ae Ω z.val, turnField_ae (G.val 1),
        turnField_ae (G.val 2), hΔ] with x hx h₁ h₂ hω
      refine hx.trans ?_
      change turnField Ω (G.val 1) x 1 - turnField Ω (G.val 2) x 0 = curl Ω u x
      rw [h₁,h₂,turn_one,turn_zero,sub_neg_eq_add,hω]
    exact (congrArg (val Ω) (hc.1 hz).symm).trans (congrArg (turnField Ω) he)
  rw [eq]
  exact (hk.comp_clm (curl Ω)).clm_comp (turnField Ω)

end LocalizedBoundary.Spatial
