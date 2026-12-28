module
public import SingleControl.PulseRestartMesh
public import SingleControl.PassiveTracePhysical

/-! # Pulse convergence with constructed active trajectories -/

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
  {P : ℕ → V (interior A) T →L[ℝ] Load (interior A) T}

/-- Each initial value and both prescribed boundary functions are fixed before
selecting solutions. The velocity wall load uses physical arclength. -/
theorem Family.realized (c : Family tube dom s v T γ B h p)
    (l : VelocityInterpolation (interior A) K) :
    ∃ P : ℕ → V (interior A) T →L[ℝ] Load (interior A) T,
      ∃ r : ∀ n, c.State l (P n) n,
      ∀ n, Realizes (c.data n) (c.passive n) (c.initial n) (r n) := by
  have aux (n : ℕ) :
      ∃ P : V (interior A) T →L[ℝ] Load (interior A) T,
        ∃ r : c.State l P n, Realizes (c.data n) (c.passive n) (c.initial n) r :=
    (c.data n).realize (c.passive n) l (c.initial n)
      (PassiveTrace.physical_load tube dom (c.body n) (c.background n)
        (c.data n).bg.smooth (c.on_wall n))
  choose P r hr using aux
  exact ⟨P,r,hr⟩

/-- All realizations of the specified pulses converge to the same terminal
velocity. There is no selection of a subsequence or a special active solution. -/
theorem pulse_convergence_of_realized {r : ∀ n, c.State l (P n) n}
    (a : Limits c η b ω₀ J₀ Y₀ a₀ z g d₀ Z)
    (hr : ∀ n, Realizes (c.data n) (c.passive n) (c.initial n) (r n))
    (hB : 0 < B) (hγ : γ ∈ Ioc (0:ℝ) 1) (hb : 0 < b) (hT : b < T) :
    ∃ H₀ v₀, Multiplies T (ImpulseData.flow J₀ (combined Y₀ a₀ z)) H₀ ∧ Transported v₀ H₀ ∧
      Convergence l (recover dom ω₀) (load tube dom g (d₀ + Z)) v₀ (fun n => (r n).U T) := by
  exact (a.mesh hr).elim fun m => ImpulseData.convergence m (Extension.field_smooth s.smooth) hB hγ hb hT

/-- Cell testing against every smooth Dirichlet profile determines the
terminal velocity strongly in V. This includes finite-mesh existence,
the new wall trace and the combined limiting drift. -/
theorem pulse_convergence (l : VelocityInterpolation (interior A) K)
    (a : Limits c η b ω₀ J₀ Y₀ a₀ z g d₀ Z)
    (hB : 0 < B) (hγ : γ ∈ Ioc (0:ℝ) 1) (hb : 0 < b) (hT : b < T) :
    ∃ P : ℕ → V (interior A) T →L[ℝ] Load (interior A) T,
      ∃ r : ∀ n, c.State l (P n) n,
        (∀ n, Realizes (c.data n) (c.passive n) (c.initial n) (r n)) ∧
        ∃ H₀ v₀, Multiplies T (ImpulseData.flow J₀ (combined Y₀ a₀ z)) H₀ ∧ Transported v₀ H₀ ∧
          Convergence l (recover dom ω₀) (load tube dom g (d₀ + Z)) v₀ (fun n => (r n).U T) := by
  exact (c.realized l).elim fun P hp => hp.elim fun r hr =>
    ⟨P,r,hr,pulse_convergence_of_realized a hr hB hγ hb hT⟩

end SingleControl.PulseRestart
