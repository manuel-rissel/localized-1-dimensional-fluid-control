module
public import SingleControl.Theorems.JointPacketSequence
public import SingleControl.Theorems.JointLimitEnergy
public import SingleControl.Theorems.JointLimitLift
public import SingleControl.Theorems.JointLimitRegular

/-! # Full train estimates for slot-dependent amplitudes -/

@[expose] public noncomputable section
namespace SingleControl.SignedRealization
open SingleControl.CollarWave SingleControl.Signed
open Set Filter Metric MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse.Cartesian SingleControl.Cone.Rough
open Planar.ArcControl SingleControl.Separate SingleControl.Cone.Passive
open scoped Topology ContDiff

variable {Ω E Γ : Set Plane} {dom : Domain (interior Ω) Γ}
    {c : Arcs (interior Ω) Γ} {p : Densities c} {I : Law p}
    {L δ t h u τ T M N α l Q gain r R B₁ B₂ J O R₀ D A : ℝ}
    {K K₀ U : Set ℝ} {φ b ψ χ : ℝ → ℝ} {f : Frame L}
    {tube : Tube f Ω E δ} {v₀ : Setup f c p I.φ}
    {B : Inlet.Band p t} {i j : Inlet.Fibre p t}
    {F : Finset (Probe I)} {e : Persistent dom B F U} {q : Window B U u}
    {a : Aligned f c v₀.θ} {band : Band f (interior Ω) E δ R₀}
    {prep : Calibration.Preparation b} {m : Cut.OutwardLift p v₀.Y₀}
    {b₀ : ↥F → ℝ} {Φ : Inlet.Fibre p t → ℝ → ℝ} {G : LevelGrid K₀ K h}
variable {ι : Type} [Fintype ι] {Ψ : ι → ℝ → ℝ}

open SingleControl.WavePacket SingleControl.WavePacket.Word
open SingleControl.Pulse
open scoped InnerProductSpace
variable [Live I B j U] {W G : List (Leg q.levels)} {η : ℕ → ℝ}
  {plan : JointGridPlan tube v₀ a band q e j m K α b₀ τ M N prep Ψ χ gain r R B₂ J O}
  {a₀ b₁ S : ℝ}


open SingleControl.Mesh SingleControl.Pulse.Cartesian.SlotEnergy

namespace JointGridTrial
variable (g : JointGridTrial tube v₀ a band q e j m K α b₀ τ M N prep Ψ χ
  gain r R B₂ J O W G T D h)
  {n : ℕ} {σ : Fin n → Slot} {d : Fin n → ι → ℝ}
  {Δ γ limit slope X₀ C : ℝ} {A₀ A₁ : ℝ → ℝ} {g₀ g₁ : Signals c S}

def states (σ : Fin n → Slot) (d : Fin n → ι → ℝ) (l : Fin n) :=
  g.sources.state (σ l) (d l)

def grads (σ : Fin n → Slot) (d : Fin n → ι → ℝ) (l : Fin n) :=
  g.sources.gradient (σ l) (d l)

def slots (d : Fin n → ι → ℝ) (l : Fin n) := g.sources.wall (d l)

theorem train (hB : 0 ≤ B₂) (hD : D ≤ C)
    (hen : MeshEnvelope dom f E δ (Fintype.card ι * Calibration.envelope B₂) T M (gain*h) C)
    (hr : ∀ l, (σ l).r = T^6*(gain*h)) (ha : ∀ l i, |d l i| ≤ O) :
    PassageBounds dom g.transport σ (g.states σ d) h C ∧
      ∀ l, ∃ W, TimePacket dom (σ l).r C (σ l).stop (g.states σ d l) W := by
  have aux (l : Fin n) : (∃ W, TimePacket dom (σ l).r C (σ l).stop (g.states σ d l) W) ∧
      PhysicalBounds dom (σ l).r C (g.transport (g.states σ d l (σ l).stop)) := by
    obtain ⟨V,hc,he,hv⟩ := g.sources.envelope (hr l) hB (ha l)
    obtain ⟨ht,hp⟩ := hen (hr l) hc he hv g.applied.executes.step (g.applied.executes.acts _)
    exact ⟨⟨V,ht⟩,hp⟩
  exact ⟨⟨(g.estimates C hD).contract,(g.estimates C hD).displace,fun l => (aux l).2⟩,
    fun l => (aux l).1⟩

theorem material
    (hB : 0 ≤ B₂) (hD : D ≤ C)
    (hen : MeshEnvelope dom f E δ (Fintype.card ι * Calibration.envelope B₂) T M (gain*h) C)
    (hr : ∀ l, (σ l).r = T^6*(gain*h)) (ha : ∀ l i, |d l i| ≤ O)
    (hC : 0 ≤ C) (pack : Packed S Δ σ)
    (hs : History.Started Finset.univ (begins σ) (ends σ) γ h S)
    (hc : C*h ≤ 1) (hw : T^6*(gain*h) ≤ C*h)
    (hm : ∀ l, (σ l).bound ≤ C*h) (hb : T^6*(gain*h)*Pulse.mass b ≤ C*h)
    (hv : Velocity S C (fun t => A₀ t • v₀.Y₀))
    (hy : ∀ᵐ x ∂volume.restrict (interior Ω), ‖v₀.Y₀ x‖ ≤ C)
    (hn : ∀ t, A₁ t = A₀ t + Mesh.total (driftTrain b σ) t)
    (he : ∀ᵐ t ∂time S, g₁ t = g₀ t + slotWall (wallTrain b σ (fun _ => 1)) (g.slots d) t) :
    SlotMaterial dom c v₀.Y₀ S Δ γ h C σ A₁ A₀ g₁ g₀ (g.slots d)
      (wallTrain b σ (fun _ => 1)) (driftTrain b σ) (g.states σ d) (g.grads σ d) := by
  refine ⟨hC,pack,hs,hc,fun i => (hr i).trans_le hw,hm,?_,
    fun i => (drift_train_smooth prep.smooth σ i).continuous,hv,hy,
    fun i => scaled_support prep.support (σ i) 1,
    fun i => (gamma_support prep.support (σ i)).2,hn,he,
    fun i t ht => g.sources.trace (hr i) (d i) ht,
    fun i => g.sources.passive (hr i) (d i),(g.train hB hD hen hr ha).2⟩
  intro i
  unfold driftTrain driftPulse
  rw [gamma_budget _ _ (σ i).pos,hr i]
  exact hb

theorem regular
    (mat : SlotMaterial dom c v₀.Y₀ S Δ γ h C σ A₁ A₀ g₁ g₀ (g.slots d)
      (wallTrain b σ (fun _ => 1)) (driftTrain b σ) (g.states σ d) (g.grads σ d))
    (hr : ∀ l, (σ l).r = T^6*(gain*h)) (hf : ∀ i, 0 < origin (σ i) (γ*h))
    (ho : StrictMono (ends σ)) (hc : ContDiff ℝ ∞ A₀)
    (hl : 0 ≤ limit) (ha : ∀ t ∈ Icc 0 S, |A₀ t| ≤ limit)
    (hv : ∀ i, (∫ t in Icc (origin (σ i) (γ*h)) (σ i).stop, |deriv A₀ t|) ≤ X₀)
    (hx : 1 ≤ X₀) (he : ∀ᵐ t ∂time S, g₀ t = A₀ t • v₀.q)
    (hs : SmoothLift (v₀.value dom) (v₀.diff dom) slope) :
    SlotRegular mat v₀.q v₀.smooth (fun l => g.sources.smooth_extension (d l))
      limit slope X₀ := by
  refine ⟨hf,ho,v₀.wind,?_,hc,wall_train_smooth prep.smooth σ _,hl,ha,hv,hx,he,
    v₀.vanishes,fun l => g.sources.extension_off (d l),v₀.datum,
    fun l => g.sources.extension_wall (d l),hs,fun i => g.sources.square (hr i) _,
    fun i => g.sources.extension_graph (hr i) _⟩
  rw [show A₁ = fun t => A₀ t + Mesh.total (driftTrain b σ) t from funext mat.split]
  exact hc.continuous.add (continuous_finsetSum _ fun i _ =>
    (drift_train_smooth prep.smooth σ i).continuous)

end JointGridTrial
end SingleControl.SignedRealization
