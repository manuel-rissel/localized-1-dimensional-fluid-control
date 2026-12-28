module

public import Boundary.Global
public import Boundary.CurlTest
public import Boundary.AtlasDensity
public import Boundary.AtlasTruncate
public import PDE.Spaces.Sobolev.Calculus.Potential.SimplyConnected

/-!
# Inversion of curl on a simply connected planar domain

A curl-free field has a locally square-integrable weak potential.
We do not need a global estimate for this potential. First truncate
its values so that the gradient changes little in L². Then extend
and smooth the bounded potential. The resulting ambient gradients
annihilate every tangent solenoidal field, including their own limit.
-/
@[expose] public section
noncomputable section
namespace LocalizedBoundary
open Filter Set MeasureTheory Spatial
open scoped Topology

variable {Ω Γ : Set Plane}

/-- Triangle inequality split at an intermediate vector field. -/
theorem two_errors {μ : Measure Vec} {f g v : Vec → Vec} {ε : ℝ}
    (hε : 0 < ε)
    (h1 : eLpNorm (fun x => f x - v x) 2 μ < ENNReal.ofReal (ε/2))
    (h2 : eLpNorm (fun x => v x - g x) 2 μ < ENNReal.ofReal (ε/2)) :
    eLpNorm (fun x => f x - g x) 2 μ < ENNReal.ofReal ε := by
  have ha := eLpNorm_add_le (μ := μ) (f := fun x => f x - v x)
    (g := fun x => v x - g x) (show (1 : ENNReal) ≤ 2 by norm_num)
  have he : (fun x => f x - v x) + (fun x => v x - g x) = fun x => f x - g x :=
    funext fun x => sub_add_sub_cancel _ _ _
  rw [he] at ha
  refine ha.trans_lt ?_
  have hb := ENNReal.add_lt_add h1 h2
  rwa [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves] at hb

/-- The potential argument only needs the field in L². -/
theorem Domain.gradients_of_closed (h : Domain Ω Γ) (u : H Ω)
    (hu : ∀ i j : Fin 2, ∀ q : Vec → ℝ, ContDiff ℝ (⊤ : ℕ∞) q → HasCompactSupport q →
      tsupport q ⊆ region Ω →
      (∫ x in region Ω, u (vectorEquiv.symm x) j * fderiv ℝ q x (unit i)) =
        (∫ x in region Ω, u (vectorEquiv.symm x) i * fderiv ℝ q x (unit j))) :
    GradientLimit Ω u := by
  let F : Vec → Vec := fun x => u (vectorEquiv.symm x)
  have ho := region_open h.isOpen
  have hb := region_bounded h.bounded
  have hg : SobolevSpace.Boundary.HasContDiffGraphBoundary 2 (region Ω) := h.graphBoundary
  obtain ⟨p,hp,hloc,hd⟩ := SobolevSpace.exists_weak_potential_of_weakly_closed ho
    h.region_simplyConnected F (local_component_memLp h.isOpen u)
    (fun i j φ hs => hu i j φ.toFun φ.contDiff φ.hasCompactSupport hs)
  apply gradientLimit_of_euclid h.isOpen
  intro ε hε
  obtain ⟨a,V,ha,hV,hD,herr⟩ := atlas_truncate ho hb p F hp hloc
    (velocity_memLp h.isOpen u) hd (ε/2) (half_pos hε)
  obtain ⟨q,hq,k,he⟩ := atlas_density ho hb hg a V ha hV hD (ε/2) (half_pos hε)
  exact ⟨q,hq,k,two_errors (f := euclidGrad q) (g := F) (v := V) hε he herr⟩

theorem Domain.gradients (h : Domain Ω Γ) (u : X Ω) (hu : curl Ω u = 0) :
    GradientLimit Ω (val Ω u) :=
  h.gradients_of_closed _ (curl_test h.isOpen u hu)

theorem Domain.elliptic (h : Domain Ω Γ) : Elliptic Ω :=
  elliptic_of_gradients h h.gradients

theorem Domain.curl_bijective (h : Domain Ω Γ) : Function.Bijective (curl Ω) :=
  h.elliptic.bijective h.isOpen

theorem Domain.compact_velocity (h : Domain Ω Γ) : IsCompactOperator
    ((val Ω).comp (reconstruction h.curl_bijective).toContinuousLinearMap) :=
  Spatial.compact_reconstruction h.curl_bijective h.elliptic.rellich

end LocalizedBoundary
