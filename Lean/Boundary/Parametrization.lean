module
public import Boundary.Subarc
public import Boundary.RiemannMap
public import Boundary.Cayley
public import Boundary.Conformal

/-!
# The conformal parametrization and the remaining boundary data

Simple connectivity gives a disc parametrization. A rotation followed by
the inverse Riemann map sends the Cayley coordinate to the domain.
The extension problem concerns smoothness up to the wall and the choice
of a pole away from the selected closed subarc.
-/
@[expose] public section

variable [spatialPair : LocalizedBoundary.GatePair]

noncomputable section
namespace LocalizedBoundary
open Set Spatial HalfPlane
open scoped Topology
variable {Ω Γ : Set Plane}

structure DiscMap (Ω : Set Plane) where
  g : ℂ → ℂ
  holo : DifferentiableOn ℂ g (Metric.ball 0 1)
  bij : BijOn g (Metric.ball 0 1) (plane.symm '' Ω)

omit spatialPair in
theorem Domain.discMap (h : Domain Ω Γ) : Nonempty (DiscMap Ω) := by
  obtain ⟨x,hx⟩ := h.nonempty
  obtain ⟨_,g,_,hg,_,hb,_⟩ := h.riemann_map hx
  exact ⟨⟨g,hg,hb⟩⟩

def DiscMap.chart (d : DiscMap Ω) (w : ℂ) := realChart (d.g ∘ cayley w)

omit spatialPair in
theorem DiscMap.bijective (d : DiscMap Ω) {w : ℂ} (hw : ‖w‖ = 1) :
    BijOn (d.chart w) upper Ω :=
  realChart_bij (d.bij.comp (cayley_bij hw))

omit spatialPair in
theorem DiscMap.conformal (d : DiscMap Ω) {w : ℂ} (hw : ‖w‖ = 1)
    {F : Plane → Plane} (he : EqOn F (d.chart w) upper) (z : Plane) (hz : z ∈ upper) :
    fderiv ℝ F z (0,1) = Transit.turn (fderiv ℝ F z (1,0)) :=
  realChart_conformal (d.holo.comp (cayley_holo w) (cayley_bij hw).mapsTo) he z hz

/-- Extension to the wall of an already constructed disc parametrization.
The phase selects the point of the circle at infinity. -/
structure WallExtension (d : DiscMap Ω) (c : Chart Ω Γ) where
  phase : ℂ
  unitPhase : ‖phase‖ = 1
  F : Plane → Plane
  G : Plane → Plane
  s : ℝ → ℝ
  k : ℝ
  extend : EqOn F (d.chart phase) upper
  regular : ContDiff ℝ 1 F
  pole : ContDiff ℝ 1 G
  overlap : ∀ z : Plane, 0 ≤ z.2 → z ≠ 0 → G z = F (invertAt k z)
  labels : Continuous s
  increasing : StrictMonoOn s (Icc 0 5)
  gap : k ∈ Ioo (s 2) (s 3)
  wall : ∀ y ∈ Ioo (0:ℝ) 5, F (s y,0) = c.ξ y

namespace WallExtension
variable {d : DiscMap Ω} {c : Chart Ω Γ} (a : WallExtension d c)

def Formula (H : Plane → ℝ) :=
  ∃ C : ℝ, ∀ x y : ℝ, 0 < y →
    Real.pi * H (a.F (x,y)) = C + ∫ t, kernel a.s x y t

def logChart (ho : IsOpen Ω) {H : Plane → ℝ} (h : a.Formula H) : LogChart c H where
  F := a.F
  G := a.G
  s := a.s
  k := a.k
  isOpen := ho
  domain := (d.bijective a.unitPhase).congr a.extend.symm
  regular := a.regular
  pole := a.pole
  overlap := a.overlap
  labels := a.labels
  increasing := a.increasing.mono (Icc_subset_Icc (by norm_num) (by norm_num))
  gap := a.gap
  wall := by
    intro y hy
    obtain ⟨h₁,h₂⟩ := band hy
    exact a.wall y ⟨by linarith,by linarith⟩
  potential := h

theorem oriented (ho : IsOpen Ω) {H : Plane → ℝ} (h : a.Formula H)
    (ht : ∀ y ∈ Ioo (0:ℝ) 5, vector (deriv c.ξ y) = c.rate y • turn (c.n y)) :
    (a.logChart ho h).Oriented :=
  ⟨a.increasing,a.wall,d.conformal a.unitPhase a.extend,ht⟩

end WallExtension
end LocalizedBoundary
