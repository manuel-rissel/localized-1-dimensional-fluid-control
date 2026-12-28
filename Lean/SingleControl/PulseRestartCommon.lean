module
public import SingleControl.PulseRestartLimit
public import SingleControl.PulseRestartUnique

/-! # One terminal value for all realized meshes -/

@[expose] public noncomputable section
namespace SingleControl.PulseRestart
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse SingleControl.Pulse.Cartesian SingleControl.Cone.Rough
open SingleControl.AppendixWall (Correction wallPair wall)
open SingleControl.Calibration (Wall)
open SingleControl.ImpulseGeneral SingleControl.ImpulseData
open SingleControl.PassiveTrace (Packet)
open scoped ContDiff Topology InnerProductSpace

variable {A E Γ : Set Plane} {dom : Domain (interior A) Γ} {v : H1 (interior A)}
  {s : Switched.Stream} {T K B b γ δ J : ℝ} {l : VelocityInterpolation (interior A) K}
  {f : Frame J} {tube : Tube f A E δ}
  {κ : ℕ → Type} [∀ n, Fintype (κ n)] {m : ℕ} {p : ∀ n, κ n × Fin m → Slot} {h : ℕ → ℝ}
  {η : Type} [Fintype η] {E₀ : Type} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
  [FiniteDimensional ℝ E₀] {J₀ : E₀ →ₗ[ℝ] H (interior A)} {Y₀ : E₀}
  {z : Lp E₀ 2 (time T)} {a₀ : Lp ℝ 2 (time T)}
  {g : Lp (H (interior A)) 2 (time T)} {d₀ Z : Correction J T} {ω₀ : Scalar (interior A)}
variable {c : Family tube dom s v T γ B h p}

/-- The effective endpoint can be fixed before choosing trajectories on
the meshes. The first conjunct also proves that the class of realizations
is nonempty. The graph-norm conclusion is for the whole sequence. -/
theorem common_limit (l : VelocityInterpolation (interior A) K)
    (a : Limits c η b ω₀ J₀ Y₀ a₀ z g d₀ Z)
    (hB : 0 < B) (hγ : γ ∈ Ioc (0:ℝ) 1) (hb : 0 < b) (hT : b < T) :
    (∃ P : ℕ → V (interior A) T →L[ℝ] Load (interior A) T,
      ∃ r : ∀ n, c.State l (P n) n,
      ∀ n, Realizes (c.data n) (c.passive n) (c.initial n) (r n)) ∧
    ∃ H₀ v₀ w U y, Multiplies T (ImpulseData.flow J₀ (combined Y₀ a₀ z)) H₀ ∧
      Transported v₀ H₀ ∧ Path l 1 (recover dom ω₀) w (load tube dom g (d₀ + Z) + v₀ w) U ∧
      val (interior A) y = U T ∧
      ∀ (P : ℕ → V (interior A) T →L[ℝ] Load (interior A) T)
        (r : ∀ n, c.State l (P n) n),
        (∀ n, Realizes (c.data n) (c.passive n) (c.initial n) (r n)) →
          (∀ᶠ n in atTop, val (interior A) (strongValue (interior A) ((r n).U T)) = (r n).U T) ∧
          Tendsto (fun n => strongValue (interior A) ((r n).U T)) atTop (𝓝 y) := by
  refine ⟨c.realized l,?_⟩
  refine (pulse_convergence l a hB hγ hb hT).elim fun P h => h.elim fun r hr => ?_
  refine (a.mesh hr.1).elim fun m => (m.data.sequence hb.le).elim fun R hR => ?_
  refine hr.2.elim fun H₀ s₁ => s₁.elim fun v₀ h₁ => ?_
  refine h₁.2.2.elim fun w q => q.elim fun U t => t.elim fun y hy => ?_
  refine ⟨H₀,v₀,w,U,y,h₁.1,h₁.2.1,hy.1,hy.2.1,?_⟩
  intro P' r' hr'
  refine (pulse_convergence_of_realized a hr' hB hγ hb hT).elim fun H₂ q₂ =>
    q₂.elim fun v₂ h₂ => ?_
  exact same_terminal dom (hb.trans hT).le hR.1 hR.2.1 h₁.1 h₁.2.1 h₂.1 h₂.2.1
    hy.1 hy.2.1 h₂.2.2

end SingleControl.PulseRestart
