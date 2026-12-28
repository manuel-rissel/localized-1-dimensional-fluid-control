module

public import Planar.WallEvolution.Local
public import Planar.InteriorProof.PropSeed

/-! # Radial streams and their iterated Laplacians -/

@[expose] public noncomputable section
namespace Planar.Interior.DiskControl
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane}
set_option maxHeartbeats 1500000

open Shifts
variable {o : Plane} {R : ℝ} {p f g : Plane → ℝ} {dom : Domain Ω Γ}
local notation "μ" => volume.restrict Ω

open Moments

def Radial (o : Plane) (p : Plane → ℝ) : Prop :=
  ∃ F : ℝ → ℝ, ContDiff ℝ ∞ F ∧ p = move (F ∘ Profile.sq) o

theorem Radial.smooth (hp : Radial o p) : ContDiff ℝ ∞ p := by
  obtain ⟨F,hF,rfl⟩ := hp
  exact move_smooth (hF.comp Seed.sq_smooth) _

/-- The ordinary radial Laplacian in the variable s = |x-o|². -/
def radialLap (F : ℝ → ℝ) (s : ℝ) := 4 * (deriv F s + s * deriv (deriv F) s)

theorem radialLap_smooth {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (radialLap F) := by
  have hd := (contDiff_infty_iff_deriv.mp hF).2
  exact contDiff_const.mul (hd.add (contDiff_id.mul (contDiff_infty_iff_deriv.mp hd).2))

theorem lap_formula {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (o : Plane) :
    planarLap (move (F ∘ Profile.sq) o) = move (radialLap F ∘ Profile.sq) o := by
  have hg : ContDiff ℝ ∞ (fun s => 2 * deriv F s) :=
    contDiff_const.mul (contDiff_infty_iff_deriv.mp hF).2
  have hf := hF.comp Seed.sq_smooth
  rw [lap_eq _ (move_smooth hf _)]
  unfold move
  rw [lap_shift _ hf]
  suffices lap (F ∘ Profile.sq) = radialLap F ∘ Profile.sq by rw [this]
  let d := fun s => 2 * deriv F s
  have h₁ : part (1,0) (F ∘ Profile.sq) = (d ∘ Profile.sq) * Prod.fst := by
    funext x
    rw [Seed.radial_part (hF.differentiable (by simp))]
    simp [d]
    ring
  have h₂ : part (0,1) (F ∘ Profile.sq) = (d ∘ Profile.sq) * Prod.snd := by
    funext x
    rw [Seed.radial_part (hF.differentiable (by simp))]
    simp [d]
    ring
  have hd (s : ℝ) : deriv d s = 2 * deriv (deriv F) s :=
    (((contDiff_infty_iff_deriv.mp hF).2.differentiable
      (by simp) s).hasDerivAt.const_mul 2).deriv
  change ContDiff ℝ ∞ d at hg
  have h := hg.comp Seed.sq_smooth
  rw [lap,h₁,h₂,part_mul _ h contDiff_fst,part_mul _ h contDiff_snd]
  funext x
  have h' : Differentiable ℝ d := hg.differentiable (by simp)
  simp only [Pi.add_apply,Pi.mul_apply,Seed.radial_part h',Function.comp_apply,hd]
  simp [part,Profile.sq,radialLap,d,(hasFDerivAt_fst (𝕜 := ℝ) (p := x)).fderiv,
    (hasFDerivAt_snd (𝕜 := ℝ) (p := x)).fderiv]
  ring

theorem Radial.laplacian (hp : Radial o p) : Radial o (planarLap p) := by
  obtain ⟨F,hF,rfl⟩ := hp
  exact ⟨_,radialLap_smooth hF,lap_formula hF o⟩

/-- Circular fields transport every concentric vorticity trivially. -/
theorem Radial.cancel (hp : Radial o p) (hf : Radial o f) (x : Plane) :
    fderiv ℝ f x (Extension.field p x) = 0 := by
  obtain ⟨P,hP,rfl⟩ := hp
  obtain ⟨F,hF,rfl⟩ := hf
  change part (-(part (0,1) (move (P ∘ Profile.sq) o) x),
    part (1,0) (move (P ∘ Profile.sq) o) x) (move (F ∘ Profile.sq) o) x = 0
  unfold move
  simp only [part_shift _ _ (hP.comp Seed.sq_smooth),part_shift _ _ (hF.comp Seed.sq_smooth),
    Seed.radial_part (hF.differentiable (by simp)),Seed.radial_part (hP.differentiable (by simp))]
  ring

end Planar.Interior.DiskControl
