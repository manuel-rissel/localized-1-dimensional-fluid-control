module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.InletProfiles
public import Boundary.Statement

/-!
# Boundary control on two independently chosen arcs

This module adapts the weak equations of Boundary.Equation to two disjoint
arclength intervals with arbitrary lengths. The gap between the intervals
is a coordinate convention. It places no restriction on the positions of
the two arcs on the wall. The normal and curl are prescribed by their two
Green identities. The construction of the explicit pair assumes a control
criterion for saturating profiles.
-/

@[expose] public section
noncomputable section
namespace Planar.ArcControl
open Set MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped InnerProductSpace Topology

/-- Disjoint wall arcs parametrized by positively oriented arclength. -/
structure Arcs (Ω Γ : Set Plane) where
  L : ℝ
  d : ℝ
  e : ℝ
  pos : 0 < L
  gap : L < d
  length_pos : d < e
  ξ : ℝ → Plane
  n : ℝ → Vec
  smooth : ContDiff ℝ (⊤ : ℕ∞) ξ
  regular : ContDiff ℝ (⊤ : ℕ∞) n
  inj : InjOn ξ (Icc 0 L ∪ Icc d e)
  wall : MapsTo ξ (Icc 0 L ∪ Icc d e) Γ
  oriented : ∀ y ∈ Icc 0 L ∪ Icc d e, vector (deriv ξ y) = turn (n y)
  normal : ∀ y ∈ Icc 0 L ∪ Icc d e, ∃ ρ : Plane → ℝ,
    ContDiff ℝ (⊤ : ℕ∞) ρ ∧ ρ (ξ y) = 0 ∧ gradient ρ (ξ y) ≠ 0 ∧
    (∀ᶠ x in 𝓝 (ξ y), x ∈ Ω ↔ ρ x < 0) ∧
    n y = ‖gradient ρ (ξ y)‖⁻¹ • gradient ρ (ξ y)

variable {Ω Γ : Set Plane} (c : Arcs Ω Γ)

def region := Ioo 0 c.L ∪ Ioo c.d c.e

/-- Both densities are extended by zero in the arclength variable. -/
structure Densities where
  u : ℝ → ℝ
  v : ℝ → ℝ
  smooth_u : ContDiff ℝ (⊤ : ℕ∞) u
  smooth_v : ContDiff ℝ (⊤ : ℕ∞) v
  in_pos : ∀ y ∈ Ioo 0 c.L, 0 < u y
  in_off : ∀ y ∉ Ioo 0 c.L, u y = 0
  out_pos : ∀ y ∈ Ioo c.d c.e, 0 < v y
  out_off : ∀ y ∉ Ioo c.d c.e, v y = 0
  mass_u : (∫ y, u y) = 1
  mass_v : (∫ y, v y) = 1

variable {c} (p : Densities c) (q φ : ℝ → ℝ)

/-- The second profile is specified by its normal and vorticity components. -/
def Saturates : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) q ∧ ContDiff ℝ (⊤ : ℕ∞) φ ∧
  (∀ y ∉ region c, q y = 0) ∧ (∀ y ∉ Ioo 0 c.L, φ y = 0) ∧
  (∫ y, q y) = 0 ∧
  (∃ C : ℝ, ∀ y ∈ region c, |q y / Wall.q₀ p.u p.v y| ≤ C) ∧
  (StrictMonoOn (fun y => q y / Wall.q₀ p.u p.v y) (Ioo 0 c.L) ∨
   StrictAntiOn (fun y => q y / Wall.q₀ p.u p.v y) (Ioo 0 c.L)) ∧
  tsupport φ = Icc 0 c.L

theorem explicit_saturates : Saturates p (Wall.q₁ c.L p.u p.v) p.u := by
  have hu : Integrable p.u := p.smooth_u.continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (K := Icc 0 c.L) isCompact_Icc
      fun y hy => Ioo_subset_Icc_self (by_contra fun h => hy (p.in_off y h)))
  have hv : Integrable p.v := p.smooth_v.continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (K := Icc c.d c.e) isCompact_Icc
      fun y hy => Ioo_subset_Icc_self (by_contra fun h => hy (p.out_off y h)))
  have ho : ∀ y ∈ Ioo 0 c.L, p.v y = 0 :=
    fun y hy => p.out_off y (fun hz => (not_lt.mpr c.gap.le) (hz.1.trans hy.2))
  obtain ⟨_,_,hzero,_,_,hb,hm,hs⟩ :=
    Wall.general_inlet c.pos hu hv p.mass_u p.mass_v p.in_pos p.in_off ho
  have hl : ContDiff ℝ (⊤ : ℕ∞) (Wall.label c.L) :=
    contDiff_const.add (contDiff_id.div_const _)
  refine ⟨(contDiff_const.mul p.smooth_v).sub (hl.mul p.smooth_u),p.smooth_u,?_,
    p.in_off,hzero,⟨2,?_⟩,Or.inl hm,hs⟩
  · intro y hy
    simp [Wall.q₁,p.in_off y (fun h => hy (Or.inl h)),p.out_off y (fun h => hy (Or.inr h))]
  · intro y hy
    have hin : y ∈ Ioo 0 c.L ∪ Function.support p.v :=
      hy.imp_right (fun h => (p.out_pos y h).ne')
    obtain ⟨h₁,h₂⟩ := hb y hin
    exact abs_le.mpr ⟨by linarith,h₂.le⟩

/-- The arclength coordinates give unit Jacobian on each integration interval. -/
structure Trajectory (ν T : ℝ) (F : ℝ → H Ω) (α β : ℝ → ℝ) where
  U : ℝ → H Ω
  u : ℝ → H1 Ω
  ω : ℝ → Scalar Ω
  Dω : Fin 2 → ℝ → Scalar Ω
  continuous : ContinuousOn U (Icc 0 T)
  energy : MemLp u 2 (volume.restrict (Ioo 0 T))
  value : ∀ t ∈ Ioc 0 T, (u t).val 0 = U t
  curl : ∀ t ∈ Ioc 0 T, IsCurl (u t) (ω t)
  curl_continuous : ContinuousOn ω (Ioc 0 T)
  curl_energy : ∀ a : ℝ, 0 < a → ∀ i, MemLp (Dω i) 2 (volume.restrict (Ioo a T))
  momentum : Momentum ν T U u F
  normal : ∀ t ∈ Icc 0 T, ∀ ψ : Plane → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
    (∫ x in Ω, ⟪gradient ψ x, U t x⟫_ℝ) =
      ∫ y in region c, ψ (c.ξ y) * (α t * Wall.q₀ p.u p.v y + β t * q y)
  vorticity : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ (i : Fin 2) (ψ : Plane → ℝ),
    ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
    (∫ x in Ω, ω t x * fderiv ℝ ψ x (axis i) + Dω i t x * ψ x) =
      ∫ y in region c, ψ (c.ξ y) * c.n y i * (β t * φ y)

/-- The inherited control window has length T, hence is exactly (0,T). -/
def Controls : Prop :=
  ∀ ν T : ℝ, 0 < ν → 0 < T → ∀ u₀ ∈ Solenoidal Ω, ∀ F : ℝ → H Ω,
  MemLp F 2 (volume.restrict (Icc 0 T)) → ∀ k : ℕ, 1 ≤ k →
  ∀ L : X Ω →L[ℝ] EuclideanSpace ℝ (Fin k), ∀ v : X Ω, ∀ ε : ℝ, 0 < ε →
  ∃ α β : ℝ → ℝ, Control T T α ∧ Control T T β ∧
    ∃ s : Trajectory p q φ ν T F α β, s.U 0 = u₀ ∧
    ∃ y : X Ω, s.U T = val Ω y ∧ ‖y-v‖ < ε ∧ L y = L v

/-- A sufficient criterion for control by two boundary inputs. -/
def Criterion : Prop :=
  ∀ Ω Γ : Set Plane, Domain Ω Γ → ∀ c : Arcs Ω Γ, ∀ p : Densities c,
    ∀ q φ : ℝ → ℝ, Saturates p q φ → Controls p q φ

/-- The explicit pair of boundary profiles for arbitrary smooth densities. -/
def PairedArcControl : Prop :=
  ∀ Ω Γ : Set Plane, Domain Ω Γ → ∀ c : Arcs Ω Γ, ∀ p : Densities c,
    Controls p (Wall.q₁ c.L p.u p.v) p.u

theorem boundary_of_criterion (h : Criterion) : PairedArcControl :=
  fun Ω Γ dom c p => h Ω Γ dom c p _ _ (explicit_saturates p)

end Planar.ArcControl
