module
public import SingleControl.Theorems.JointLimitTwo
public import SingleControl.Theorems.JointLimitFixed
public import SingleControl.Theorems.JointLimitSignal

/-! # Choosing the mesh family and angle sequence from a single plan -/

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
variable [Live I B j U] {W G : List (Leg q.levels)}
  {plan : JointGridPlan tube v₀ a band q e j m K α b₀ τ M N prep Ψ χ gain r R B₂ J O}
  {a₀ b₁ S : ℝ}



open SingleControl.Calibration

variable {s K₁ η ε : ℝ} {K₃ P : Type} [TopologicalSpace K₃] [TopologicalSpace P]
  {ℓ : VelocityInterpolation (interior Ω) K₁}
  {X : C(K₃,Solenoidal (interior Ω))} {F₀ : C(K₃,Reset.Drive (interior Ω) S)}
  {α₀ α₁ : P → ℝ → ℝ} {β₀ : ι → P → ℝ → ℝ} {I₀ : Set ℝ}
  {U₀ : P → Lp ℝ 2 (time S)} {Z₀ : P → ι → Lp ℝ 2 (time S)}
  {M₀ : Scalar (interior Ω) →L[ℝ] H (interior Ω)}
  {D₀ : P → Cone.Rough.V (interior Ω) S →L[ℝ] Load (interior Ω) S}
  {H : ℝ}

variable [CompactSpace K₃] [T2Space K₃] [CompactSpace P] [T2Space P]
  {y : ι → Cone.Rough.BoundaryData c} {G₀ : C(P,Signals c S)}
  {Z : C(K₃ × P,Scalar (interior Ω))}

/-- A clock is chosen once per angle, jointly for all profiles and all
prescribed parameters. Every corrected nonlinear endpoint comes from the
analytic solver at that angle. -/
theorem JointGridPlan.list_limits
    (plan : JointGridPlan tube v₀ a band q e j m K α b₀ τ M N prep Ψ χ gain r R B₂ J O)
    (ℓ : VelocityInterpolation (interior Ω) K₁)
    (X : C(K₃,Solenoidal (interior Ω))) (F₀ : C(K₃,Reset.Drive (interior Ω) S))
    (hη : 0 < η) (hε : 0 < ε)
    (ha : 0 < a₀) (hab : a₀ < b₁) (hb : b₁ < s) (hs : s < S)
    (hA : Cone.Background S S I₀ α₀) (hsup : I₀ ⊆ Ioo a₀ b₁)
    (hd : ∀ i, Continuous (fun z : P × ℝ => β₀ i z.1 z.2))
    (hβ : ∀ i k, ∀ t ∈ Icc 0 S, |β₀ i k t| ≤ O)
    (hsβ : ∀ k i, tsupport (β₀ i k) ⊆ Ioo a₀ b₁)
    (hy : ∀ i, ⇑(y i) =ᵐ[Cone.Inlet.ds c] copies dom B F j u (Ψ i))
    (hg : ∀ k, ∀ᵐ t ∂time S, G₀ k t = α₀ k t • v₀.q + ∑ i, β₀ i k t • y i)
    (hi : ∀ k, JointWall.Idle s (α₀ k) (G₀ k))
    (hz : ∀ l k, JointWall.Reads dom v₀.Y₀ (X l) (F₀ l) (α₀ k) (G₀ k) (Z (l,k))) :
    ListLimits c dom v₀.Y₀ I.φ X F₀ α₀ β₀ Z a₀ b₁ η ε := by
  obtain ⟨H₀,hH,hY⟩ := profile_bound v₀.lift dom
  obtain ⟨ρ,hρ⟩ := amplitude_exists S (Clock.refund_smooth a₀).continuous
  choose U₀ hU using fun k => amplitude_exists S (hA.valid k).smooth.continuous
  have hc (i : ι) (k : P) : Continuous (β₀ i k) :=
    (hd i).comp (continuous_const.prodMk continuous_id)
  choose R' hR using fun k i => amplitude_exists S (hc i k)
  obtain ⟨C,⟨base,hbase⟩,hcorr⟩ := channels_refund hA hU hρ dom hH hY
  obtain ⟨θ,hθ,hcase⟩ := angle_sequence hη a₀ b₁ α gain b
    (plan.timed_sequence ha (hb.trans hs) hab)
  let d := angleCost a₀ b₁ α gain b ∘ θ
  let μ := meanShift gain b ∘ θ
  let hD' := fun n => hcorr (d n) (hcase n).2.1
  let D' := fun n => (hD' n).choose
  obtain ⟨W₀,_,hM⟩ := drift_multiplier dom m α b₀ gain
  let ht := fun n => hM (θ n) (hcase n).1.le
  let M' := fun n => (ht n).choose
  have runs (n : ℕ) : Nonempty (SlotRound tube dom ℓ a₀ b₁ s (μ n) X F₀ v₀.q y v₀.Y₀ I.φ
      α₀ β₀ (fun k => U₀ k + d n • ρ) R' (D' n) (M' n) v₀.M η ε
      (correctionConstant gain M B₂ J r R * θ n * Real.sqrt L)) := by
    obtain ⟨W,G,D,hD,⟨clock⟩⟩ := (hcase n).2.2.2
    exact clock.round ℓ X F₀ hD (hcase n).1 hη hε ha hab hb hs hA hsup hd hβ hU hρ
      (fun k i => amplitude_window (hR k i) (hsβ k i)) hy (hcase n).2.2.1
      (hD' n).choose_spec (ht n).choose_spec.2
  have hd' : Tendsto d atTop (𝓝 0) := (Signed.grid_cost a₀ b₁ α gain b).comp hθ
  have hμ : Tendsto μ atTop (𝓝 0) := (mean_zero gain b).comp hθ
  exact Calibration.list_limits hY (ha.trans (hab.trans hb)) hs hbase hR hsβ
    (fun k => sumTrace_signal (hg k) (hU k) (hR k)) hi hz
    (tendsto_nhdsWithin_iff.mp hθ).1 hd' hμ
    (fun n => (ht n).choose_spec.1) (fun n => (hD' n).choose_spec)
    (fun n => (runs n).some)

end SingleControl.SignedRealization
