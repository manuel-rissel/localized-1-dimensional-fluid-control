module
public import SingleControl.AwayBarrier
public import SingleControl.EnergyTable
public import Planar.DiskControl.Moments

/-! # The normalized radial vorticity on an exceptional disk -/

@[expose] public noncomputable section
namespace SingleControl.Theorems.Torque
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar Planar.Interior Passage Shifts WallEvolution AngularExample DiskControl
open SingleControl.Energy
open scoped Topology InnerProductSpace ContDiff

variable {Ω Γ : Set Plane} {dom : Domain Ω Γ} {o : Plane} {R : ℝ}

variable {p f g : Plane → ℝ}

theorem scale_radial (hp : Radial o p) (c : ℝ) : Radial o (c • p) := by
  obtain ⟨F,hF,rfl⟩ := hp
  exact ⟨c • F,contDiff_const.smul hF,rfl⟩

theorem radial_sub (hf : Radial o f) (hg : Radial o g) : Radial o (f-g) := by
  obtain ⟨F,hF,rfl⟩ := hf
  obtain ⟨G,hG,rfl⟩ := hg
  exact ⟨F-G,hF.sub hG,rfl⟩

theorem scale_lap (hp : Radial o p) (c : ℝ) : planarLap (c • p) = c • planarLap p :=
  funext (Reversal.lap_scale c hp.smooth)

theorem scale_support (h : tsupport f ⊆ Ω) (c : ℝ) : tsupport (c • f) ⊆ Ω :=
  (tsupport_smul_subset_right (fun _ => c) f).trans h

theorem wall_zero (dom : Domain Ω Γ) (h : tsupport f ⊆ Ω) (x : Plane) (hx : x ∈ frontier Ω) :
    f x = 0 := image_eq_zero_of_notMem_tsupport
      (fun he => hx.2 (dom.isOpen.interior_eq.symm ▸ h he))

/-- Use the radial inverse on an annulus so that the stream is smooth even
at the origin. Its Laplacian is compactly supported and has unit mass. -/
theorem unit_mass (dom : Domain Ω Γ) (ho : diskAt Ω o) :
    ∃ p : Plane → ℝ, Radial o p ∧ (∀ x ∈ frontier Ω, p x = 0) ∧
      tsupport (planarLap p) ⊆ Ω ∧ (∫ x, planarLap p x) = 1 := by
  obtain ⟨p,hp,hz,hi,hm⟩ := annulus dom ho
  let c := (∫ x, planarLap p x)⁻¹
  refine ⟨c • p,scale_radial hp c,fun x hx => by simp [hz x hx],?_,?_⟩
  · rw [scale_lap hp]
    exact scale_support hi _
  · rw [scale_lap hp]
    simp only [Pi.smul_apply,smul_eq_mul,integral_const_mul]
    exact inv_mul_cancel₀ hm.ne'

def weight (o : Plane) (R : ℝ) (x : Plane) := Profile.sq (x-o) - R^2

def coefficient (Ω : Set Plane) (o : Plane) (R : ℝ) (f : Plane → ℝ) : ℝ :=
  ∫ x in Ω, weight o R x * f x

/-- The vorticity prescribed in the disk construction. -/
def corrected (b : ℝ) (f : Plane → ℝ) : Plane → ℝ :=
  (1/4 : ℝ) • f - (b/16) • planarLap f

theorem corrected_support (h : tsupport f ⊆ Ω) (b : ℝ) :
    tsupport (corrected b f) ⊆ Ω :=
  (tsupport_sub _ _).trans (union_subset (scale_support h _)
    (scale_support ((planarLap_support f).trans h) _))

theorem corrected_radial (hf : Radial o f) (b : ℝ) : Radial o (corrected b f) :=
  radial_sub (scale_radial hf _) (scale_radial hf.laplacian _)

theorem corrected_lap (hp : Radial o p) (b : ℝ) :
    planarLap (corrected b p) = corrected b (planarLap p) := by
  unfold corrected
  funext x
  rw [lap_difference (scale_radial hp _).smooth (scale_radial hp.laplacian _).smooth,
    scale_lap hp,scale_lap hp.laplacian]
  rfl

end SingleControl.Theorems.Torque
