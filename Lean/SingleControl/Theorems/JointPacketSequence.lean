module
public import SingleControl.Theorems.JointPacketPassive
public import SingleControl.Theorems.JointPacketPlan
public import SingleControl.Theorems.JointPacketProduct
public import SingleControl.SignedGridSequence
public import SingleControl.ClockTiming

/-! # A joint sequence of signed physical grids and slot times -/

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


namespace JointGridTrial

variable (g : JointGridTrial tube v₀ a band q e j m K α b₀ τ M N prep Ψ χ
  gain r R B₂ J O W G T D h)

def transport : Scalar (interior Ω) →L[ℝ] Scalar (interior Ω) :=
  g.applied.v.operator dom.isOpen

def packet (i : ι) := g.transport (g.sources.source i).unit

theorem sent (i : ι) :
    ∃ w, Calibration.Delivered f Ω E δ B₂ M J gain T r R h
      (testTrace f v₀.θ dom B F j u (Ψ i)) (g.packet i) w :=
  (g.sources.source i).sent (g.estimates D le_rfl)

theorem sample (s : Pulse.Slot) (d : ι → ℝ) :
    g.transport (g.sources.state s d s.stop) = ∑ i, d i • g.packet i :=
  g.sources.sample g.transport s d

theorem moves (s : Pulse.Slot) (d : ι → ℝ) :
    Motion.Moves
      (twoSurvivors dom m (W.map (q.run e a band (gain*h)))
        (G.map (q.run e a band (gain*h))) α b₀ T (gain*h)) g.applied.v.active
      (delivery dom m (W.map (q.run e a band (gain*h)))
        (G.map (q.run e a band (gain*h))) α b₀ T (gain*h))
      (g.sources.state s d s.stop) (∑ i, d i • g.packet i) := by
  rw [← g.sample]
  exact g.applied.executes.acts _

end JointGridTrial

theorem JointGridPlan.common_subsequence
    (plan : JointGridPlan tube v₀ a band q e j m K α b₀ τ M N prep Ψ χ gain r R B₂ J O)
    (hT : 0 < T) (he : Tendsto η atTop (𝓝[>] 0))
    (d : ∀ n, JointGridTrial tube v₀ a band q e j m K α b₀ τ M N prep Ψ χ
      gain r R B₂ J O W G T D (η n)) :
    ∃ p' : ℕ → ℕ, StrictMono p' ∧
      Nonempty (Calibration.JointLimit tube dom c v₀.θ B₂ M J gain T r R
        (fun i => copies dom B F j u (Ψ i)) (η ∘ p') (fun i n => (d (p' n)).packet i)) :=
  Calibration.joint_limit (z := fun i n => (d n).packet i) tube dom v₀.aligned plan.inlet
    plan.size plan.floor plan.ceiling plan.gain_pos hT he (fun i n => (d n).sent i)

/-- One choice of step sizes, radii, stamps, physical transports and limiting
densities. The choice is made before the sequence of temporal coefficients. -/
structure JointClock (plan : JointGridPlan tube v₀ a band q e j m K α b₀ τ M N prep Ψ χ
    gain r R B₂ J O) (W G : List (Leg q.levels)) (T D S a₀ b₁ : ℝ) where
  k : ℕ → ℕ
  η : ℕ → ℝ
  trial : ∀ n, JointGridTrial tube v₀ a band q e j m K α b₀ τ M N prep Ψ χ
    gain r R B₂ J O W G T D (η n)
  slot : ∀ n, Fin (k n) → Pulse.Slot
  timed : ∀ n, Clock.Timing S a₀ b₁ (η n) (T^6*(gain*η n)) (slot n)
  limit : Calibration.JointLimit tube dom c v₀.θ B₂ M J gain T r R
    (fun i => copies dom B F j u (Ψ i)) η (fun i n => (trial n).packet i)

theorem JointGridPlan.timed_sequence
    (plan : JointGridPlan tube v₀ a band q e j m K α b₀ τ M N prep Ψ χ gain r R B₂ J O)
    (ha : 0 < a₀) (hb : b₁ < S) (hab : a₀ < b₁) :
    ∀ᶠ T : ℝ in 𝓝[>] 0, ∃ (W G : List (Leg q.levels)) (D : ℝ), 0 ≤ D ∧
      Nonempty (JointClock plan W G T D S a₀ b₁) := by
  filter_upwards [plan.cells,eventually_small] with T hcells hT
  obtain ⟨W,G,D,hD,hd⟩ := hcells
  refine ⟨W,G,D,hD,?_⟩
  let P (n : ℕ) (h : ℝ) := Nonempty (JointGridTrial tube v₀ a band q e j m K α b₀ τ M N
    prep Ψ χ gain r R B₂ J O W G T D h) ∧
    ∃ σ : Fin n → Pulse.Slot, Clock.Timing S a₀ b₁ h (T^6*(gain*h)) σ
  obtain ⟨k,η,hη,hk⟩ := mesh_choice (P := P) hab (by
    filter_upwards [hd,below_eventually (16*(T^6*gain)^2) zero_lt_one,self_mem_nhdsWithin]
      with h hh hsmall hpos
    have hp : 0 < h := hpos
    have hr := mul_pos (pow_pos hT.1 6) (mul_pos plan.gain_pos hp)
    intro n hn
    refine ⟨hh,_,Clock.timing ha hb hn hp hr ?_⟩
    calc
      _ = (16*(T^6*gain)^2*h)*h := by ring
      _ < h := by simpa using (mul_lt_mul_of_pos_right hsmall hp))
  let d (n : ℕ) : JointGridTrial tube v₀ a band q e j m K α b₀ τ M N prep Ψ χ
      gain r R B₂ J O W G T D (η n) := Classical.choice (hk n).2.2.1
  choose σ hσ using fun n => (hk n).2.2.2
  obtain ⟨p',_,⟨z⟩⟩ := plan.common_subsequence hT.1 hη d
  exact ⟨⟨k ∘ p',η ∘ p',fun n => d (p' n),fun n => σ (p' n),fun n => hσ (p' n),z⟩⟩

end SingleControl.SignedRealization
