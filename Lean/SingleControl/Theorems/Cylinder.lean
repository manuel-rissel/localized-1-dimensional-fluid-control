module
public import SingleControl.Theorems.Pressure
public import SingleControl.MotionUnique

/-! # The two laws with a space-time force and physical pressure

Both laws use the same representative of the prescribed cylinder force.
The pressure and endpoint identities in each case belong to the same velocity.
-/

@[expose] public noncomputable section
namespace SingleControl.Theorems
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial Planar.ArcControl
open scoped Topology ContDiff InnerProductSpace
variable {Ω Γ : Set Plane} {ν T : ℝ} {F : ℝ → H Ω}

/-- The pressure is a distribution in time with zero spatial mean.
The homogeneous solution retains its two wall identities. -/
theorem interior_physical (d : Interior.SmoothDomain Ω)
    (hf : MemLp F 2 (volume.restrict (Ioo 0 T)))
    {x : H Ω} {y : X Ω} (hs : Interior.Solves Ω ν T x F y) :
    ∃ u : Planar.Interior.InteriorFlow Ω ν T F, u.U 0 = x ∧ u.U T = val Ω y ∧
      (∃ p, Pressure.MomentumWithPressure ν T u.U
        (fun t => Wall.Kinetic.vectorField (fun i => u.Dω i t)) F p) ∧
      ∀ e : EnergyVelocity Ω ν T x F, EqOn u.U e.U (Icc 0 T) := by
  obtain ⟨a,ht,_,⟨u,hu⟩,he⟩ := hs
  refine ⟨u,?_,?_,interior_momentum d u hf,fun e => ?_⟩
  · rw [hu,a.initial]
  · rw [hu,ht]
  · rw [hu]
    exact (he e).1

variable {ω₀ : Set Plane}

/-- Main theorem on the original cylinder. The two coefficients share
the target and observation map, with a separate bound for the flux primitive. -/
theorem main_cylinder (dom : Domain Ω Γ) {c : Arcs Ω Γ} (p : Densities c)
    (hsub : ω₀ ⊆ Ω) {z : Plane} {a : ℝ} (ha : 0 < a)
    (hω : Interior.ClosedDisk z (3*a) ⊆ ω₀)
    {b ε ζ : ℝ} (hν : 0 < ν) (hb : 0 ≤ b) (ht : b < T) (hε : 0 < ε) (hζ : 0 < ζ)
    {x : H Ω} (hx : Interior.Orthogonal Ω x)
    {B : ℝ × Plane → Vec} (hB : MemLp B 2 (volume.restrict (Ioo 0 T ×ˢ Ω)))
    (v : X Ω) {k : ℕ} (hk : 1 ≤ k) (G : X Ω → EuclideanSpace ℝ (Fin k))
    {U : Set (X Ω)} (hU : U ∈ 𝓝 v)
    (hG : ContDiffOn ℝ 1 G U) (hs : Function.Surjective (fderiv ℝ G v)) :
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
        u.U 0 = x ∧ u.U T = val Ω y ∧
        (∃ P, Pressure.MomentumWithPressure ν T u.U u.vortGradient F P) ∧
        (∀ e : Wall.Motion p p.u ν T F α, e.U 0 = x → EqOn u.U e.U (Icc 0 T)) ∧
        y ∈ U ∧ ‖y-v‖ < ε ∧ G y = G v) := by
  obtain ⟨F,hF,hr,hn⟩ := ForceFubini.of_cylinder hB
  obtain ⟨⟨α,hα,hc,hw,y,hy,hu⟩,β,m,w,hβ,hd,hb',hi,hp,hm,hT,he⟩ :=
    main_theorem dom p hsub ha hω hν hb ht hε hζ hx hF v hk G hU hG hs
  have d : Interior.SmoothDomain Ω :=
    ⟨dom.isOpen,dom.bounded,dom.nonempty,dom.simplyConnected,dom.smooth⟩
  obtain ⟨u,hu₀,hut,huP,huq⟩ :=
    interior_physical d (load_memLp hα.continuous (Interior.field Ω ha z) hF) hy
  exact ⟨F,hF,hr,hn,⟨α,hα,hc,hw,y,u,hy,hu₀,hut,huP,huq,hu⟩,
    β,m,w,hβ,hd,hb',hi,hp,hm,hT,Pressure.motion_momentum dom m hF,
    fun e h => m.unique e dom hν hF (hm.trans h.symm),he⟩

end SingleControl.Theorems
