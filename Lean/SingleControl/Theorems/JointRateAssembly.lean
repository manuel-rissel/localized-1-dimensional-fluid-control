module
public import SingleControl.Theorems.JointRateEndpoints
public import SingleControl.Theorems.JointLimitFixed
public import SingleControl.Theorems.JointLimitSignal

/-! # One angle and one mesh for a prescribed uniform error -/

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

private theorem controlled_angle
    (hη : 0 < η) (hε : 0 < ε) (a₀ b₁ α gain C₀ : ℝ) (b : ℝ → ℝ)
    {P : ℝ → Prop} (hP : ∀ᶠ T in 𝓝[>] 0, P T) :
    ∃ T ∈ Ioc (0:ℝ) 1, gain*T ≤ 1 ∧ C₀*(gain*T) ≤ ε/2 ∧
      |angleCost a₀ b₁ α gain b T| ≤ 1 ∧ 2*angleCost a₀ b₁ α gain b T < η/2 ∧ P T := by
  have ht : Tendsto (fun T : ℝ => gain*T) (𝓝[>] 0) (𝓝 0) := by
    have ht' : Tendsto (fun T : ℝ => T) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using ht'.const_mul gain
  have h : Tendsto (angleCost a₀ b₁ α gain b) (𝓝[>] 0) (𝓝 0) := Signed.grid_cost a₀ b₁ α gain b
  suffices he : ∀ᶠ T in 𝓝[>] 0, T ∈ Ioc (0:ℝ) 1 ∧ gain*T ≤ 1 ∧ C₀*(gain*T) ≤ ε/2 ∧
      |angleCost a₀ b₁ α gain b T| ≤ 1 ∧ 2*angleCost a₀ b₁ α gain b T < η/2 ∧ P T from he.exists
  filter_upwards [hP,Ioc_mem_nhdsGT zero_lt_one,ht.eventually (gt_mem_nhds zero_lt_one),
    (ht.const_mul C₀).eventually (gt_mem_nhds (show C₀*0 < ε/2 by rw [mul_zero]; exact half_pos hε)),
    h.abs.eventually (gt_mem_nhds (show |(0:ℝ)| < 1 by simp)),
    (h.const_mul 2).eventually (gt_mem_nhds (show 2*(0:ℝ) < η/2 by rw [mul_zero]; exact half_pos hη))]
    with T hp hT h₁ h₂ h₃ h₄
  exact ⟨hT,le_of_lt h₁,le_of_lt h₂,le_of_lt h₃,h₄,hp⟩

/-- Choose an angle for the uniform half-tolerance. The realized trial at
the selected mesh then meets the full accuracy and primitive bounds. -/
theorem JointGridPlan.realizes_by_rate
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
    ∃ B, JointWall.Realizes dom v₀.Y₀ I.φ X F₀ α₀ G₀ B η ε := by
  obtain ⟨H₀,hH,hY⟩ := profile_bound v₀.lift dom
  obtain ⟨ρ,hρ⟩ := amplitude_exists S (Clock.refund_smooth a₀).continuous
  choose U₀ hU using fun k => amplitude_exists S (hA.valid k).smooth.continuous
  have hc (i : ι) (k : P) : Continuous (β₀ i k) :=
    (hd i).comp (continuous_const.prodMk continuous_id)
  choose R' hR using fun k i => amplitude_exists S (hc i k)
  obtain ⟨C,⟨base,hbase⟩,hcorr⟩ := channels_refund hA hU hρ dom hH hY
  obtain ⟨C₀,_,hrate⟩ := plan.uniform_endpoints ℓ X F₀ a₀ b₁ ρ (ha.trans (hab.trans hb)).le hs
    hA hβ hU hR hbase (fun k => sumTrace_signal (hg k) (hU k) (hR k)) hi hz
  obtain ⟨T,hT,hgT,hhalf,hsize,hsmall,W,G,D,hD,⟨clock⟩⟩ :=
    controlled_angle hη hε a₀ b₁ α gain C₀ b (plan.timed_sequence ha (hb.trans hs) hab)
  obtain ⟨D₀,hD₀⟩ := hcorr (angleCost a₀ b₁ α gain b T) hsize
  obtain ⟨_,_,hm⟩ := drift_multiplier dom m α b₀ gain
  obtain ⟨M₀,_,hM⟩ := hm T hT.1.le
  obtain ⟨z⟩ := clock.round ℓ X F₀ hD hT.1 hη hε ha hab hb hs hA hsup hd hβ hU hρ
    (fun k i => amplitude_window (hR k i) (hsβ k i)) hy hsmall hD₀ hM
  have he := hrate (Ioc_subset_Icc_self hT) hgT hD₀ hM z
  refine z.of_half_error (Z := Z) hA hd hε (fun k => (he k).trans hhalf) ?_
  intro l k w hw
  exact hw.unique (hz l k) v₀.lift (hA.valid k).smooth.continuous
    ((ha.trans (hab.trans (hb.trans hs))).le)

end SingleControl.SignedRealization
