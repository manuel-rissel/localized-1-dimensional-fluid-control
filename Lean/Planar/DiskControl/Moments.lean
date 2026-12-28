module

public import Planar.DiskControl.Fields
public import Planar.InteriorProof.PropPunctured

/-! # The change of angular momentum under a Laplacian -/

@[expose] public noncomputable section
namespace Planar.Interior.DiskControl
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane}
set_option maxHeartbeats 1500000

open Shifts
variable {o : Plane} {R : ℝ} {p f g : Plane → ℝ} {dom : Domain Ω Γ}
local notation "μ" => volume.restrict Ω
open Passage
open WallEvolution (state)
variable {U V Z P Q : Data Ω}

theorem lap_mass (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    (∫ x, planarLap f x) = 0 := by
  simpa [Four.eval] using integral_four_lap ⟨1,0,0,0⟩ hf hc

theorem lap_moments (dom : Domain Ω Γ) (hf : ContDiff ℝ ∞ f) (hi : tsupport f ⊆ Ω)
    (h : ⇑U.1 =ᵐ[μ] planarLap f) :
    circulation (state dom U) = 0 ∧ ∀ z : Plane, moment z (state dom U) = 4 * ∫ x, f x := by
  have hc := compact_of_inside dom hi
  have he : ⇑(curl Ω (state dom U)) =ᵐ[μ] planarLap f := by
    rw [state,curl_reconstruction]
    exact h
  constructor
  · rw [circulation,integral_congr_ae he]
    simpa [Four.eval] using four_lap_on_domain ⟨1,0,0,0⟩ hf hc hi
  intro z
  let q : Four := ⟨Profile.sq z,-2*z.1,-2*z.2,1⟩
  have hq (x : Plane) : q.eval x = Profile.sq (x-z) := by
    simp [Four.eval,q,Profile.sq]
    ring
  have hh := four_lap_on_domain q hf hc hi
  simp only [hq,show q.radial = 1 from rfl,mul_one] at hh
  refine Eq.trans ?_ hh
  exact integral_congr_ae (Eventually.mono he fun x hx => congrArg (Profile.sq (x-z) * ·) hx)

structure Chain (dom : Domain Ω Γ) (o : Plane) (U V Z : Data Ω) : Prop where
  first : Swirl dom o U
  second : Swirl dom o V
  third : Swirl dom o Z
  next : U.2.2.2 = V.1
  last : V.2.2.2 = Z.1
  mass : circulation (state dom V) = 0
  nonzero : ∀ z, moment z (state dom V) ≠ 0
  zero : circulation (state dom Z) = 0
  vanishes : ∀ z, moment z (state dom Z) = 0

/-- The vorticities of the three velocities are ζ, Δζ and Δ²ζ.
The last velocity is invisible to every circulation and angular test. -/
theorem chain (dom : Domain Ω Γ) (ho : diskAt Ω o) :
    ∃ U V Z : Data Ω, Chain dom o U V Z := by
  obtain ⟨p,hp,hz,hi,hm⟩ := annulus dom ho
  have hf := hp.laplacian
  have hg := hf.laplacian
  have hj := (planarLap_support _).trans hi
  have hk := (planarLap_support _).trans hj
  have wall {f : Plane → ℝ} (h : tsupport f ⊆ Ω) (x : Plane) (hx : x ∈ frontier Ω) :
      f x = 0 := image_eq_zero_of_notMem_tsupport
    (fun he => hx.2 (dom.isOpen.interior_eq.symm ▸ h he))
  let U := datum dom hf.smooth hi
  let V := datum dom hg.smooth hj
  let Z := datum dom hg.laplacian.smooth hk
  have hv := lap_moments (U := V) dom hf.smooth hi (datum_ae dom _ hj)
  have hw := lap_moments (U := Z) dom hg.smooth hj (datum_ae dom _ hk)
  refine ⟨U,V,Z,swirl_of_field dom hp hz hi,swirl_of_field dom hf (wall hi) hj,
    swirl_of_field dom hg (wall hj) hk,?_,?_,hv.1,?_,hw.1,?_⟩
  · exact Lp.ext ((datum_lap dom hf.smooth hi).trans (datum_ae dom hg.smooth hj).symm)
  · exact Lp.ext ((datum_lap dom hg.smooth hj).trans (datum_ae dom hg.laplacian.smooth hk).symm)
  · intro z
    rw [hv.2]
    exact (mul_pos (by norm_num) hm).ne'
  · intro z
    rw [hw.2,lap_mass hf.smooth (compact_of_inside dom hi),mul_zero]

end Planar.Interior.DiskControl
