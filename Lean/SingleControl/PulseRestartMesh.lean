module
public import SingleControl.PulseRestartFamily
public import SingleControl.ImpulseSmooth

/-! # Constructing the hypotheses of the end-time limit -/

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
  {J₀ : E₀ →ₗ[ℝ] H (interior A)} {Y₀ : E₀}
  {z : Lp E₀ 2 (time T)} {a₀ : Lp ℝ 2 (time T)}
  {g : Lp (H (interior A)) 2 (time T)} {d₀ Z : Correction J T} {ω₀ : Scalar (interior A)}
variable {c : Family tube dom s v T γ B h p}
  {P : ℕ → V (interior A) T →L[ℝ] Load (interior A) T}

/-- Physical solution on mesh number n. -/
abbrev Family.State (c : Family tube dom s v T γ B h p)
    (l : VelocityInterpolation (interior A) K)
    (P : V (interior A) T →L[ℝ] Load (interior A) T) (n : ℕ) :=
  Raw dom (Extension.field s.ψ) (v.val 0) T γ (h n) B (p n) l
    (load tube dom (c.body n) (c.background n)) P

variable {r : ∀ n, c.State l (P n) n}

theorem Limits.expansion (a : Limits c η b ω₀ J₀ Y₀ a₀ z g d₀ Z)
    (hr : ∀ n, Realizes (c.data n) (c.passive n) (c.initial n) (r n)) :
    Expansion A h a.fields a.weight
      (fun n i => ((r n).motion i).S) (fun n i => ((r n).motion i).F) := by
  have hS : (fun n i => ((r n).motion i).S) = fun n i => ((c.data n).motion i).S :=
    funext fun n => (hr n).survivor
  have hF : (fun n i => ((r n).motion i).F) = fun n i => ((c.data n).motion i).F :=
    funext fun n => (hr n).partial_map
  rw [hS,hF]
  exact a.shift

theorem Limits.moment (a : Limits c η b ω₀ J₀ Y₀ a₀ z g d₀ Z)
    (hr : ∀ n, Realizes (c.data n) (c.passive n) (c.initial n) (r n)) :
    Incoming f A h a.wall (fun n => (r n).incoming) := by
  have he : (fun n => (r n).incoming) = fun n => (c.data n).added (c.passive n) :=
    funext fun n => (hr n).incoming
  rw [he]
  exact a.packet

theorem Limits.mesh (a : Limits c η b ω₀ J₀ Y₀ a₀ z g d₀ Z)
    (hr : ∀ n, Realizes (c.data n) (c.passive n) (c.initial n) (r n)) :
    Nonempty (ImpulseData.Physical tube r η b (recover dom ω₀) J₀ Y₀ a₀ z g d₀ Z) := by
  obtain ⟨U,_,hU⟩ := (c.data 0).wind
  refine ⟨{
    scale := a.scale
    cell := a.cell
    fields := a.fields
    weight := a.weight
    cap := a.cap
    nonneg := a.nonneg
    bound := a.bound
    shift := a.expansion hr
    wall := a.wall
    trace := a.trace
    step := a.step
    packet := a.moment hr
    weak := a.weak
    U := U
    acts := hU
    regular := a.regular
    normal := a.normal
    e := a.e
    values := a.values
    velocity := a.velocity
    first := ?_
    strong := a.strong
    signal := a.signal
    sample := ?_
    amplitude := a.amplitude
    start := ImpulseData.initial dom a.curl_limit (fun n => (hr n).initial)
    force := c.body
    forcing := a.forcing
    background := c.background
    approx := a.approx
    equation _ := rfl
    off := ?_
    quiet := a.quiet
    last := a.last }⟩
  · intro n
    rw [(hr n).signal]
    exact a.first n
  · intro n
    rw [(hr n).amplitude]
    exact a.sample n
  · intro n
    rw [(hr n).amplitude]
    exact a.off n

end SingleControl.PulseRestart
