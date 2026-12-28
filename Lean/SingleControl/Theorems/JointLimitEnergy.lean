module
public import SingleControl.Theorems.JointLimitEnvelope

/-! # Uniform energy on the full finite sum transported by one word pair -/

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


open SingleControl.Pulse
open scoped InnerProductSpace
variable [Live I B j U]
  (S : JointSources tube v₀ q e j K₀ K prep Ψ χ τ T h M gain r R B₂ J O)
  {s : Pulse.Slot} {v : ℝ}

/-- Joint control of the incident and transported states. The constant is
independent of the realization and number of physical slots. -/
def MeshEnvelope (dom : Domain (interior Ω) Γ) (f : Frame L) (E : Set Plane)
    (δ H T M ℓ C : ℝ) : Prop :=
  ∀ {s : Slot} {W : Flow} {z : ℝ → Scalar (interior Ω)} {v : Scalar (interior Ω)}
    {S D : Set Plane} {F : Plane → Plane},
    s.r = T^6*ℓ → ContinuousOn (Function.uncurry W) (Flux.times s.stop s.r ×ˢ Ω) →
    (∀ t ∈ Flux.times s.stop s.r, Envelope f Ω E δ s.r H (W t)) →
    (∀ t ∈ Flux.times s.stop s.r, ⇑(z t) =ᵐ[volume.restrict (interior Ω)] W t) →
    Motion.Step (interior Ω) S D F (M*ℓ) → Motion.Moves S D F (z s.stop) v →
    TimePacket dom s.r C s.stop z W ∧ PhysicalBounds dom s.r C v

theorem fine_envelope (tube : Tube f Ω E δ) (dom : Domain (interior Ω) Γ)
    (hB : 0 ≤ B₂) (hT : 0 < T) (M : ℝ) (hg : 0 < gain) (n : ℕ) :
    ∃ C₀ ≥ 0, ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ C ≥ C₀,
      MeshEnvelope dom f E δ (n * Calibration.envelope B₂) T M (gain*h) C := by
  have he : 0 ≤ n * Calibration.envelope B₂ := by unfold Calibration.envelope; positivity
  obtain ⟨V,hV,hv⟩ := Calibration.time_packet tube dom _ he
  obtain ⟨N,_,hn⟩ := Calibration.shifted_physical tube dom _ (M/T^6) he
  refine ⟨max V N,hV.trans (le_max_left _ _),?_⟩
  have ht := (scale_down (pow_pos hT 6)).comp (scale_down hg)
  filter_upwards [ht.eventually hv,ht.eventually hn] with h hv' hn'
  intro C hC s W z v S D F hr hc hp ha hs hm
  simp only [Function.comp_apply,← hr] at hv' hn'
  obtain ⟨y,hy⟩ := hv' hc hp
  refine ⟨packet_transfer hy ((le_max_left _ _).trans hC) ha,?_⟩
  have h' : Motion.Step (interior Ω) S D F (M/T^6*s.r) := by
    rw [hr,← mul_assoc,div_mul_cancel₀ _ (pow_pos hT 6).ne']
    exact hs
  have he' : s.stop ∈ Flux.times s.stop s.r :=
    right_mem_Icc.mpr (sub_le_self _ (sq_nonneg _))
  exact (hn' (hp _ he') (ha _ he') h' hm).mono ((le_max_right _ _).trans hC)

end SingleControl.SignedRealization
