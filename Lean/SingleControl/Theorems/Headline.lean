module
public import SingleControl.Theorems.Cylinder
public import SingleControl.Theorems.ArcVolume
public import SingleControl.Theorems.Combination

/-! # Fixed profiles in arbitrary accessible regions

The disk, arcs and their normalized densities can be fixed before the
force, initial state, viscosity, terminal window or observation map.
The second assertion works for every admissible pair of arcs and densities.
-/

@[expose] public noncomputable section
namespace SingleControl.Theorems
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial Planar.ArcControl
open scoped Topology ContDiff

/-- Localized control for the two laws, with pressure for the same velocities,
and the signed volume through each controlled arc. Set b = 0 to use the whole interval. -/
theorem localized_control {Ω Γ ω₀ : Set Plane} (dom : Domain Ω Γ)
    (ho : IsOpen ω₀) (hn : ω₀.Nonempty) (hsub : ω₀ ⊆ Ω) :
    (∃ c : Arcs Ω Γ, Nonempty (Densities c)) ∧
    ∃ (z : Plane) (a : ℝ) (ha : 0 < a), Interior.ClosedDisk z (3*a) ⊆ ω₀ ∧
    Interior.Works Ω ω₀ (Interior.formula a z) ∧
    ∀ (c : Arcs Ω Γ) (p : Densities c),
    ∀ ν T b ε ζ : ℝ, 0 < ν → 0 ≤ b → b < T → 0 < ε → 0 < ζ →
    ∀ x : H Ω, Interior.Orthogonal Ω x → ∀ B : ℝ × Plane → Vec,
    MemLp B 2 (volume.restrict (Ioo 0 T ×ˢ Ω)) →
    ∀ v : X Ω, ∀ k : ℕ, 1 ≤ k → ∀ G : X Ω → EuclideanSpace ℝ (Fin k),
    ∀ U ∈ 𝓝 v, ContDiffOn ℝ 1 G U → Function.Surjective (fderiv ℝ G v) →
    ∃ F : ℝ → H Ω, MemLp F 2 (volume.restrict (Ioo 0 T)) ∧
      ForceFubini.Represents B F T ∧
      eLpNorm F 2 (volume.restrict (Ioo 0 T)) = eLpNorm B 2 (volume.restrict (Ioo 0 T ×ˢ Ω)) ∧
      (∃ α : ℝ → ℝ, ContDiff ℝ ∞ α ∧ HasCompactSupport α ∧ tsupport α ⊆ Ioo b T ∧
        let A := fun t => F t + α t • Interior.field Ω ha z
        ∃ (y : X Ω) (u : Planar.Interior.InteriorFlow Ω ν T A),
          Interior.Solves Ω ν T x A y ∧ u.U 0 = x ∧ u.U T = val Ω y ∧
          (∃ P, Pressure.MomentumWithPressure ν T u.U
            (fun t => Wall.Kinetic.vectorField (fun i => u.Dω i t)) A P) ∧
          (∀ e : EnergyVelocity Ω ν T x A, EqOn u.U e.U (Icc 0 T)) ∧
          y ∈ U ∧ ‖y-v‖ < ε ∧ G y = G v) ∧
      (∃ (α : ℝ → ℝ) (u : Wall.Motion p p.u ν T F α) (y : X Ω),
        ContDiff ℝ ∞ α ∧ HasCompactSupport α ∧ tsupport α ⊆ Ioo b T ∧
        (∫ t in (0:ℝ)..T, α t) = 0 ∧
        sSup ((fun t => |∫ s in (0:ℝ)..t, α s|) '' Icc 0 T) < ζ ∧
        (∀ J ∈ ({Ioo 0 c.L,Ioo c.d c.e} : Set (Set ℝ)),
          (∫ t in (0:ℝ)..T, arcFlux p J α t) = 0 ∧
          ∀ t ∈ Icc 0 T, |∫ s in (0:ℝ)..t, arcFlux p J α s| < ζ) ∧
        u.U 0 = x ∧ u.U T = val Ω y ∧
        (∃ P, Pressure.MomentumWithPressure ν T u.U u.vortGradient F P) ∧
        (∀ e : Wall.Motion p p.u ν T F α, e.U 0 = x → EqOn u.U e.U (Icc 0 T)) ∧
        y ∈ U ∧ ‖y-v‖ < ε ∧ G y = G v) := by
  obtain ⟨c⟩ := Wall.choose_arcs dom
  obtain ⟨z,a,ha,hw⟩ := Interior.choose_scale ho hn
  refine ⟨⟨c,⟨Wall.standardDensities c⟩⟩,z,a,ha,hw,?_,?_⟩
  · rw [Interior.formula_eq ha]
    exact Interior.theorem_2_1
      ⟨dom.isOpen,dom.bounded,dom.nonempty,dom.simplyConnected,dom.smooth⟩ hsub ha hw
  intro c p ν T b ε ζ hν hb ht hε hζ x hx B hB v k hk G U hU hG hs
  obtain ⟨F,hF,hr,he,hint,α,u,y,hα,hc,hsup,hz,hu,rest⟩ :=
    main_cylinder dom p hsub ha hw hν hb ht hε hζ hx hB v hk G hU hG hs
  exact ⟨F,hF,hr,he,hint,α,u,y,hα,hc,hsup,hz,hu,
    (volumes p (admissible_of_sup hα hc hsup hz hu)).2,rest⟩

end SingleControl.Theorems
