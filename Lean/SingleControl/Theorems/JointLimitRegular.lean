module
public import SingleControl.Theorems.JointLimitSample

/-! # Reading a smooth mesh with slot-dependent data as a nonlinear cut -/

@[expose] public noncomputable section
namespace SingleControl.Mesh
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open Planar.ArcControl SingleControl.Reset SingleControl.JointWall
open SingleControl.Cone.Rough SingleControl.Wall
open scoped Topology ContDiff
open SingleControl.Pulse.Cartesian hiding recover
open scoped InnerProductSpace
open SingleControl.Pulse.Cartesian.SlotEnergy
open SingleControl.Cone.Passive (pairing)
open SingleControl.Calibration (signedDrift)
variable {E Γ : Set Plane} {dom : Domain (interior E) Γ}
  {c : Arcs (interior E) Γ} {p : Densities c} {Y : H (interior E)}
  {Q : Scalar (interior E) →L[ℝ] Scalar (interior E)}
  {n : ℕ} {σ : Fin n → Pulse.Slot} {T Δ γ h C κ R : ℝ}
  {α A₀ : ℝ → ℝ} {g g₀ : Signals c T} {q₀ : Cone.Rough.BoundaryData c} {q₁ : Fin n → Cone.Rough.BoundaryData c}
  {b₁ b₂ : Fin n → ℝ → ℝ}
  {D₁ : Fin n → ℝ → Scalar (interior E)} {L₁ : Fin n → ℝ → H (interior E)}
  {f : Drive (interior E) T} {x : Solenoidal (interior E)}
  {q : Scalar (interior E)} {l : VelocityInterpolation (interior E) R}
  {r : Fin n → Scalar (interior E)} {U : ℝ → H (interior E)}
  {u : ℝ → X (interior E)} {S : Fin n → ℝ}
  {M N : ℝ → Scalar (interior E) →L[ℝ] H (interior E)}
  {P : V (interior E) T →L[ℝ] Load (interior E) T}

open Planar.WallData (read)
variable {ζ₀ : Plane → ℝ} {ζ₁ : Fin n → Plane → ℝ} {A B X : ℝ}
  {h₀ : ContDiff ℝ ∞ ζ₀} {h₁ : ∀ i, ContDiff ℝ ∞ (ζ₁ i)}

/-- Smooth lifts, variation and strong passive boundary values.
Both boundary coefficients can have either sign. -/
structure SlotRegular (m : SlotMaterial dom c Y T Δ γ h C σ α A₀ g g₀ q₁ b₁ b₂ D₁ L₁)
    (q₀ : Cone.Rough.BoundaryData c) (h₀ : ContDiff ℝ ∞ ζ₀)
    (h₁ : ∀ i, ContDiff ℝ ∞ (ζ₁ i)) (A B X : ℝ) : Prop where
  first : ∀ i, 0 < origin (σ i) (γ*h)
  order : StrictMono (ends σ)
  wind : Wind Y
  normal : Continuous α
  smooth : ContDiff ℝ ∞ A₀
  pulse : ∀ i, ContDiff ℝ ∞ (b₁ i)
  nonneg : 0 ≤ A
  amplitude : ∀ t ∈ Icc 0 T, |A₀ t| ≤ A
  variation : ∀ i, (∫ t in Icc (origin (σ i) (γ*h)) (σ i).stop, |deriv A₀ t|) ≤ X
  one : 1 ≤ X
  base : ∀ᵐ t ∂time T, g₀ t = A₀ t • q₀
  wall₀ : OnWall c ζ₀
  wall₁ : ∀ i, OnWall c (ζ₁ i)
  data₀ : ⇑q₀ =ᵐ[Cone.Inlet.ds c] ζ₀ ∘ c.ξ
  data₁ : ∀ i, ⇑(q₁ i) =ᵐ[Cone.Inlet.ds c] ζ₁ i ∘ c.ξ
  lift : SmoothLift (read dom h₀.continuous) (read dom (smooth_gradient h₀).continuous) B
  square : ∀ i, MemLp (L₁ i) 2 (volume.restrict (Flux.times (σ i).stop (σ i).r))
  graph : ∀ i, ∀ᵐ t ∂volume.restrict (Flux.times (σ i).stop (σ i).r),
    DirichletGraph (D₁ i t - b₁ i t • read dom (h₁ i).continuous)
      (L₁ i t - b₁ i t • read dom (smooth_gradient (h₁ i)).continuous)

variable {m : SlotMaterial dom c Y T Δ γ h C σ α A₀ g g₀ q₁ b₁ b₂ D₁ L₁}
  (op : PassageBounds dom Q σ D₁ h C)
  (a : SlotRegular m q₀ h₀ h₁ A B X)

include a in
theorem SlotRegular.on_pair (i : Fin n) :
    OnPair c g σ i (γ*h) ζ₀ (ζ₁ i) A₀ (b₁ i) := by
  apply slot_local_trace _ m.wall _ a.data₀ i (a.data₁ i)
  · exact fun j => (slot_in_time m.packed j
      (right_mem_Icc.mpr (sub_le_self _ (sq_nonneg _)))).2
  filter_upwards [m.signals,a.base] with t ht he
  exact ht.trans (congrArg (· + slotWall b₁ q₁ t) he)

include a in
theorem SlotRegular.limit (hY : ProfileLift p Y) (i : Fin n)
    (hb : Before dom Y 0 x f α g Q (ends σ) r U i) :
    Tendsto (remainder σ D₁ (vorticity (interior E) U)) (𝓝[<] (σ i).stop)
      (𝓝 (old σ r D₁ i)) := by
  obtain ⟨_,hd⟩ := m.path i
  exact hb.rough_limit m.schedule a.order hY a.normal (a.first i) a.smooth (a.pulse i)
    h₀ (h₁ i) a.wall₀ (a.wall₁ i) (a.on_pair i) m.packed hd.cont

include m in
theorem SlotMaterial.agrees {i : Fin n} {s : ℝ} {W : ℝ → Scalar (interior E)}
    (hp : Prior σ i s (γ*h))
    (hw : ∀ t ∈ Ico s (σ i).stop, vorticity (interior E) U t = W (t-s)) :
    EqOn (pre (σ i) (D₁ i) (fun t => W (t-s)))
      (remainder σ D₁ (vorticity (interior E) U))
      (Ioo (origin (σ i) (γ*h)) (σ i).stop) := by
  intro t ht
  have hi := Isolated.of_schedule m.schedule i
  have he := hi.agrees (R := fun j => signedDrift (b₂ j) Y (D₁ j) - L₁ j)
    m.packed (m.passive i) (vorticity (interior E) U) ht
  rw [← he,pre,pre,Pi.sub_apply,Pi.sub_apply,hw t ⟨hp.room.trans ht.1.le,ht.2⟩]

include a in
theorem SlotRegular.slice (hY : ProfileLift p Y) (i : Fin n)
    (hf : (∫ t in Icc 0 T, ‖f t‖^2) ≤ X)
    (hb : Before dom Y 0 x f α g Q (ends σ) r U i) :
    Nonempty (Slice dom (σ i) (γ*h)
      (Energy.budget dom (read dom h₀.continuous) Y (read dom (smooth_gradient h₀).continuous) A B C T X)
      (remainder σ D₁ (vorticity (interior E) U)) (D₁ i) (fun t => A₀ t • Y)) := by
  obtain ⟨s,z',W,G,P,hp,hW,_,hw⟩ := hb.rough_motion m.schedule a.order hY a.normal
    (a.first i) a.smooth (a.pulse i) h₀ (h₁ i) a.wall₀ (a.wall₁ i) (a.on_pair i)
  obtain ⟨w,hd⟩ := m.path i
  have hg := (mul_pos m.schedule.gap m.schedule.step).le
  have he : ∀ t ∈ Icc s (σ i).stop, α t = A₀ t + b₂ i t :=
    fun t ht => (m.split t).trans (congrArg (A₀ t + ·) (hp.sum_eq m.stream ht))
  have hm := Energy.of_motion hW hg hp.room he
  have hs := (slot_in_time m.packed i (right_mem_Icc.mpr (sub_le_self _ (sq_nonneg _)))).2
  exact Energy.Data.slice ⟨hm,hg,(a.first i).le,hs,(m.radius i).trans m.step,m.nn,a.nonneg,hd,
    m.passive i,a.square i,a.graph i,m.wall i,m.stream i,m.pulse i,
    m.agrees hp hw,a.wind,a.lift,a.smooth,a.amplitude,m.drift,Lp.memLp f,
    (m.budget i).trans (m.step.trans a.one),a.variation i,hf⟩

open SingleControl.Pulse.Cartesian.LocalPath (sampleFactor)

include a op in
theorem SlotRegular.read
    (hr : ReadsKicked dom Y x f α g (ends σ) Q q)
    (hY : ProfileLift p Y) (l : VelocityInterpolation (interior E) R)
    (hT : 0 < T) (hi : ∀ i, ends σ i ∈ Ioo 0 T)
    (hn : Multiplies T (fun t => A₀ t • Y) N) (hp : Transported P N)
    (hf : (∫ t in Icc 0 T, ‖f t‖^2) ≤ X) (hγ : γ ≤ 1)
    (hs : Fine dom γ (allowance dom h₀ Y A B C T X) C h) :
    ∃ d : Calibration.Cut dom T Δ γ h (sampleFactor γ (allowance dom h₀ Y A B C T X)) C σ l
      (wallLoad dom 1 f g₀) P, Matches d x q Y A₀ Q b₂ D₁ ∧ PriorValues d := by
  refine m.read_with_left op hr hY l a.normal hT a.order hi hn hp ?_
  intro r U hb
  obtain ⟨D,hD,hd⟩ := hs
  have h₀' : 0 ≤ allowance dom h₀ Y A B C T X := le_max_left _ _
  exact m.samples hγ h₀' hD hd
    (fun i => (a.slice hY i hf (hb i)).some) (fun i => a.limit hY i (hb i))

end SingleControl.Mesh
