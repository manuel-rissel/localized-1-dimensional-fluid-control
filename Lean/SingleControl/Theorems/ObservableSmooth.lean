module
public import SingleControl.Theorems.ObservableIntegrals

/-! # Smoothness of six examples of physical observations -/

@[expose] public noncomputable section
namespace SingleControl.Theorems.Observable

open Set MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff InnerProductSpace

variable {Ω D : Set Plane}

theorem circulation_smooth (hΩ : Bornology.IsBounded Ω) (hD : D ⊆ Ω) :
    ContDiff ℝ ∞ (circulation D : X Ω → ℝ) := by
  rw [← show ⇑(circulationL hΩ D) = circulation D from
    funext fun u => (circulation_linear hΩ hD u).2]
  exact (circulationL hΩ D).contDiff

theorem momentum_smooth (hΩ : Bornology.IsBounded Ω) (hD : D ⊆ Ω) :
    ContDiff ℝ ∞ (momentum D : X Ω → ℝ) := by
  rw [← show ⇑(momentumL hΩ D) = momentum D from
    funext fun u => (momentum_linear hΩ hD u).2]
  exact (momentumL hΩ D).contDiff

theorem kinetic_smooth (hD : D ⊆ Ω) : ContDiff ℝ ∞ (kinetic D : X Ω → ℝ) := by
  rw [show (kinetic D : X Ω → ℝ) = (fun u => 1 / 2 * ‖restrictValue D (val Ω) u‖ ^ 2)
    from funext fun u => (kinetic_quadratic hD u).2]
  exact contDiff_const.mul ((restrictValue D (val Ω)).contDiff.norm_sq ℝ)

theorem enstrophy_smooth (hD : D ⊆ Ω) : ContDiff ℝ ∞ (enstrophy D : X Ω → ℝ) := by
  rw [show (enstrophy D : X Ω → ℝ) = (fun u => 1 / 2 * ‖restrictValue D (curl Ω) u‖ ^ 2)
    from funext fun u => (enstrophy_quadratic hD u).2]
  exact contDiff_const.mul ((restrictValue D (curl Ω)).contDiff.norm_sq ℝ)

variable {ι : Type} [Fintype ι]

def circulationKinetic (D : ι → Set Plane) (a b : ι → ℝ) (u : X Ω) : ℝ :=
  ∑ i, (a i * circulation (D i) u + b i * kinetic (D i) u)

def momentumEnstrophy (D : ι → Set Plane) (a b : ι → ℝ) (u : X Ω) : ℝ :=
  ∑ i, (a i * momentum (D i) u + b i * enstrophy (D i) u)

theorem circulationKinetic_smooth (hΩ : Bornology.IsBounded Ω) {D : ι → Set Plane}
    (hD : ∀ i, D i ⊆ Ω) (a b : ι → ℝ) :
    ContDiff ℝ ∞ (circulationKinetic D a b : X Ω → ℝ) := by
  unfold circulationKinetic
  apply ContDiff.sum
  intro i _
  exact (contDiff_const.mul (circulation_smooth hΩ (hD i))).add
    (contDiff_const.mul (kinetic_smooth (hD i)))

theorem momentumEnstrophy_smooth (hΩ : Bornology.IsBounded Ω) {D : ι → Set Plane}
    (hD : ∀ i, D i ⊆ Ω) (a b : ι → ℝ) :
    ContDiff ℝ ∞ (momentumEnstrophy D a b : X Ω → ℝ) := by
  unfold momentumEnstrophy
  apply ContDiff.sum
  intro i _
  exact (contDiff_const.mul (momentum_smooth hΩ (hD i))).add
    (contDiff_const.mul (enstrophy_smooth (hD i)))

end SingleControl.Theorems.Observable
