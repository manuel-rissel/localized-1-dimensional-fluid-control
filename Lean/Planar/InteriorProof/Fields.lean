module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.InteriorProof.PropLocal
public import Boundary.SmoothBackground

/-!
# Local velocity tests with moment conditions

Define the velocity space by the support and the four moments of its
vorticity. Dirichlet reconstruction gives a smooth velocity up to the
wall. Uniqueness on the closure makes point evaluation linear.
-/

@[expose] public section
noncomputable section
namespace Planar.Interior
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff Topology InnerProductSpace

variable {Ω Γ D : Set Plane} (dom : Domain Ω Γ)

/-- The local test subspace E(D), with the inherited velocity norm. -/
def tests (D : Set Plane) : Submodule ℝ (X Ω) :=
  (patchTests Ω D ⊓ LinearMap.ker (fourMoments dom)).comap (curl Ω).toLinearMap

theorem tests_iff (v : X Ω) :
    v ∈ tests dom D ↔ curl Ω v ∈ patchTests Ω D ∧ fourMoments dom (curl Ω v) = 0 := by
  rfl

theorem pair_four (v : X Ω) (p : Four) :
    pairing p v = fourDual p (fourMoments dom (curl Ω v)) :=
  (pairing_eq (p.coe_scalar dom) v).trans (fourDual_moments p dom _).symm

theorem moments_iff (v : X Ω) :
    fourMoments dom (curl Ω v) = 0 ↔ ∀ p, pairing p v = 0 := by
  constructor
  · intro h p
    rw [pair_four dom, h, map_zero]
  · intro h
    have hv : ∀ p, fourDual p (fourMoments dom (curl Ω v)) = 0 := by
      intro p
      rw [← pair_four, h]
    have aux (m : MomentVector) (hm : ∀ p, fourDual p m = 0) : m = 0 := by
      rcases m with ⟨a,b,c,d⟩
      have ha := hm ⟨1,0,0,0⟩
      have hb := hm ⟨0,1,0,0⟩
      have hc := hm ⟨0,0,1,0⟩
      have hd := hm ⟨0,0,0,1⟩
      simp [fourDual] at ha hb hc hd
      simp [ha,hb,hc,hd]
    exact aux _ hv

namespace Tests
variable {dom} (u v : tests dom D)

/-- The compactly supported vorticity of a velocity test. -/
def scalarTest : tests dom D →ₗ[ℝ] TestSpace Ω :=
  ((curl Ω).toLinearMap.comp (tests dom D).subtype).codRestrict _ (by
    intro u
    obtain ⟨f,hf,_⟩ := ((tests_iff dom u.val).mp u.property).1
    exact ⟨f,hf⟩)

def ζ : tests dom D →ₗ[ℝ] (Plane → ℝ) := (representative Ω).comp scalarTest

theorem represents : Represents (curl Ω u.val) (ζ u) :=
  representative_represents (scalarTest u)

theorem support : tsupport (ζ u) ⊆ D := by
  obtain ⟨f,hf,hs⟩ := ((tests_iff dom u.val).mp u.property).1
  rwa [(represents u).unique hf]

theorem stream_exists :
    ∃ s : Plane → ℝ, ContDiff ℝ ∞ s ∧ (∀ x ∈ frontier Ω, s x = 0) ∧
      (∀ x ∈ Ω, fderiv ℝ (fderiv ℝ s) x (1,0) (1,0) +
        fderiv ℝ (fderiv ℝ s) x (0,1) (0,1) = ζ u x) ∧
      ⇑(val Ω u.val) =ᵐ[volume.restrict Ω] turn ∘ gradient s := by
  have h := dom.smooth_stream (represents u).1 (represents u).2.2.2.symm
  rwa [reconstruction_curl] at h

def stream : Plane → ℝ := (stream_exists u).choose
theorem smooth : ContDiff ℝ ∞ (stream u) := (stream_exists u).choose_spec.1
theorem zero_boundary (x : Plane) (hx : x ∈ frontier Ω) : stream u x = 0 :=
  (stream_exists u).choose_spec.2.1 x hx
theorem laplacian (x : Plane) (hx : x ∈ Ω) :
    fderiv ℝ (fderiv ℝ (stream u)) x (1,0) (1,0) +
    fderiv ℝ (fderiv ℝ (stream u)) x (0,1) (0,1) = ζ u x :=
  (stream_exists u).choose_spec.2.2.1 x hx

def velocity : Plane → Vec := turn ∘ gradient (stream u)

theorem velocity_smooth : ContDiff ℝ ∞ (velocity u) :=
  turn.contDiff.comp (smooth_gradient (smooth u))

theorem velocity_ae : ⇑(val Ω u.val) =ᵐ[volume.restrict Ω] velocity u :=
  (stream_exists u).choose_spec.2.2.2

theorem velocity_add :
    EqOn (velocity (u + v)) (velocity u + velocity v) (closure Ω) := by
  have he : velocity (u+v) =ᵐ[volume.restrict Ω] velocity u + velocity v := by
    refine (velocity_ae _).symm.trans ?_
    rw [Submodule.coe_add,map_add]
    exact (Lp.coeFn_add _ _).trans ((velocity_ae u).add (velocity_ae v))
  have hf := (velocity_smooth (u+v)).continuous
  have hg := (velocity_smooth u).continuous.add (velocity_smooth v).continuous
  exact (Measure.eqOn_open_of_ae_eq he dom.isOpen hf.continuousOn hg.continuousOn).closure hf hg

theorem velocity_smul (a : ℝ) :
    EqOn (velocity (a • u)) (a • velocity u) (closure Ω) := by
  have he : velocity (a • u) =ᵐ[volume.restrict Ω] a • velocity u := by
    refine (velocity_ae _).symm.trans ?_
    rw [Submodule.coe_smul_of_tower,map_smul]
    refine (Lp.coeFn_smul a _).trans ?_
    filter_upwards [velocity_ae u] with x hx
    exact congrArg (a • ·) hx
  have hf := (velocity_smooth (a • u)).continuous
  have hg := (velocity_smooth u).continuous.const_smul a
  exact (Measure.eqOn_open_of_ae_eq he dom.isOpen hf.continuousOn hg.continuousOn).closure hf hg

def evaluation (x : Plane) (hx : x ∈ closure Ω) : tests dom D →ₗ[ℝ] Vec where
  toFun f := velocity f x
  map_add' f g := velocity_add f g hx
  map_smul' a f := velocity_smul f a hx

end Tests
end Planar.Interior
