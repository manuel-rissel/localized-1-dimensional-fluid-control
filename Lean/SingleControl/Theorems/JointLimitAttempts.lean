module
public import SingleControl.Theorems.JointLimitAttempt
public import SingleControl.SignedRealizationAttempts

/-! # Realizing any sufficiently fine clock with the original transport and cuts -/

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


open SingleControl.Clock
open SingleControl.Pulse.Cartesian.SlotEnergy
open SingleControl.JointWall
open SingleControl.Pulse.Cartesian.LocalPath (sampleFactor)
open SingleControl.Calibration (scaled scaled_eq SlotMeasured Channel SlotAttempt)

variable {s K₁ η ε : ℝ} {K₃ P : Type} [TopologicalSpace K₃] [CompactSpace K₃] [T2Space K₃]
    [TopologicalSpace P] [CompactSpace P] [T2Space P]
    {α₀ : P → ℝ → ℝ} {β₀ : ι → P → ℝ → ℝ} {I₀ : Set ℝ} {U₀ : P → Lp ℝ 2 (time S)}

theorem JointGridPlan.attempts_on
    (plan : JointGridPlan tube v₀ a band q e j m K α b₀ τ M N prep Ψ χ gain r R B₂ J O)
    (l₀ : VelocityInterpolation (interior Ω) K₁)
    (X : C(K₃,Solenoidal (interior Ω))) (F₀ : C(K₃,Reset.Drive (interior Ω) S))
    (W G : List (Leg q.levels))
    (hD : 0 ≤ D) (hT : 0 < T) (hη : 0 < η) (hε : 0 < ε)
    (ha : 0 < a₀) (hab : a₀ < b₁) (hbs : b₁ < s) (hs : s < S)
    (hA : Cone.Background S S I₀ α₀)
    (hd : ∀ i, Continuous (fun z : P × ℝ => β₀ i z.1 z.2))
    (hβ : ∀ i k, ∀ t ∈ Icc 0 S, |β₀ i k t| ≤ O)
    (hoff : ∀ k t, s ≤ t → α₀ k t = 0)
    (hU : ∀ k, ⇑(U₀ k) =ᵐ[time S]
      α₀ k + netCost a₀ b₁ ((α+1)*T*gain) (T^6*gain) b • refund a₀)
    (hsmall : 2*netCost a₀ b₁ ((α+1)*T*gain) (T^6*gain) b < η/2) :
    ∃ (κ C₀ C₁ C₂ R₁ R₂ : ℝ) (err : ℝ → ℝ),
      0 ≤ R₁ ∧ 0 ≤ R₂ ∧ Tendsto err (𝓝[>] 0) (𝓝 0) ∧
      ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ n : ℕ, (n:ℝ)*h = b₁-a₀ →
      ∀ g : JointGridTrial tube v₀ a band q e j m K α b₀ τ M N prep Ψ χ
        gain r R B₂ J O W G T D h,
      ∀ σ : Fin n → Pulse.Slot, Timing S a₀ b₁ h ((T^6*gain)*h) σ →
        Nonempty (SlotAttempt dom l₀ s (1/4) κ C₀ C₁ C₂ R₁ R₂ h (-(T^6*gain)*Pulse.mass b)
          σ X F₀ v₀.q v₀.Y₀ I.φ α₀ U₀ g.transport
          (fun k => Mesh.packet σ g.transport (g.states σ (listWeights σ (fun i => β₀ i k))))
          η ε (err h)) := by
  let R₀ := T^6*gain
  have hG := plan.gain_pos
  have hr : 0 < R₀ := mul_pos (pow_pos hT 6) hG
  let d := netCost a₀ b₁ ((α+1)*T*gain) R₀ b
  have hS := ((ha.trans hab).trans hbs).trans hs
  have hsm : SmoothFamily α₀ := ⟨fun k => (hA.valid k).smooth,hA.joint⟩
  obtain ⟨H,hH,hα⟩ := hsm.uniform S
  obtain ⟨limit,hl,hl₀⟩ := levels_bounded a₀ d H S hH
  obtain ⟨Y₀,hY,hy⟩ := Calibration.profile_bound v₀.lift dom
  obtain ⟨slope,hslope⟩ := v₀.smooth_lift dom
  obtain ⟨M₁,_,hj⟩ := data_bounds X F₀
  obtain ⟨M₂,_,hm⟩ := derivative_bound
  let X₀ := max 1 (max M₁ (S*H+H*(4*M₂)))
  obtain ⟨D₀,_,hen⟩ := fine_envelope tube dom plan.size hT M hG (Fintype.card ι)
  let C := max (max D₀ D) (max Y₀ (max (limit*Y₀) (max R₀ (R₀*mass b))))
  have hdc : D ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hd₀ : D₀ ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hc := hD.trans hdc
  have hYC : Y₀ ≤ C := le_max_of_le_right (le_max_left _ _)
  have hlC : limit*Y₀ ≤ C := le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  have hrC : max R₀ (R₀*mass b) ≤ C :=
    le_max_of_le_right (le_max_of_le_right (le_max_right _ _))
  let C₂ := limit*Y₀*‖curl (interior Ω)‖
  let N₀ := max M₁ (wallCost dom S limit M₁ v₀.q)
  let budget := sampleBudget dom v₀ limit slope C S X₀
  let κ := sampleFactor (1/4) budget
  have hk : 0 ≤ κ := by unfold κ sampleFactor; positivity
  have hc₂ : 0 ≤ C₂ := by unfold C₂; positivity
  obtain ⟨C₁,R₁,R₂,hl₁,hl₂,hest⟩ := estimates dom l₀ hS.le
    (show (0:ℝ) < 1/4 by positivity) hk hc hc₂ N₀
  obtain ⟨err,herr,hclose⟩ := level_limit a₀ b₁ R₀ d hA hU
  refine ⟨κ,C,C₁,C₂,R₁,R₂,err,hl₁,hl₂,herr,?_⟩
  filter_upwards [hen,fine_clock hr hsmall H C a₀ b₁,hest,Mesh.fine_small dom (1/4) budget hc]
    with h he₀ hclock hests hfit
  intro n hn g σ tm
  obtain ⟨hh,_,step,small⟩ := hclock
  have hB : ∀ k t, t ∈ Icc 0 S → |α₀ k t| ≤ H := fun k t ht => (hα k t ht).1
  have hL (k : P) := hl₀ tm (small n hn).1 (hsm.1 k).continuous (hB k)
  let A' (k : P) := level S a₀ (R₀*h) d σ (α₀ k)
  have hdiff (k : P) : ContDiff ℝ ∞ (A' k) := level_smooth (hsm.1 k)
  have hvar (k : P) (i : Fin n) : (∫ t in strip h σ i, |deriv (A' k) t|) ≤ X₀ :=
    (tm.adjusted_variation (hsm.1 k) _ (hB k) (fun t ht => (hα k t ht).2) hm i).trans
      (le_max_of_le_right (le_max_right _ _))
  choose r hr' using fun k => Calibration.amplitude_exists S (hdiff k).continuous
  choose op hop using fun k => Calibration.channel_exists dom hY hl hy (hdiff k).continuous
    (hr' k) (fun t ht => (Real.norm_eq_abs _).trans_le (hL k t ht))
  have htest := g.timed_trial (β := fun k i => β₀ i k) plan hT tm hA hd (fun k i => hβ i k) hH hB hη
    (show 0 < ε/3 by positivity) (small n hn).2 X F₀
  refine htest.elim fun Z hz => hz.elim fun g₁ hg => hg.elim fun g₀ hgg => ?_
  obtain ⟨trial,hg₀,he,read⟩ := hgg
  refine ⟨⟨Z,trial,fun x => r x.2,fun x => hclose tm x.2 _ (hr' x.2),
    fun x => A' x.2,fun x => op x.2,?_⟩⟩
  rintro ⟨i,k⟩
  have hw₀ := mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hrC) hh.le
  have hw₁ : R₀*h*mass b ≤ C*h := by
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hrC) hh.le
  have hv := channel_speed (hdiff k).continuous hl (hL k) hy hlC
  have hb : ∀ᵐ x ∂volume.restrict (interior Ω), ‖v₀.Y₀ x‖ ≤ C :=
    hy.mono (fun _ h => h.trans hYC)
  have hf : ‖Cone.Rough.wallLoad dom 1 (F₀ i) (scaled v₀.q (r k))‖ ≤ N₀ :=
    (wall_size dom (hj i).2.1 (hr' k) (hL k)).trans (le_max_right _ _)
  exact Classical.choice (g.measured (β := fun i => β₀ i k) (d₀ := d) tm plan.size hdc (he₀ C hd₀) (by unfold R₀; rw [mul_assoc])
    (fun j i => hβ i k _ (Ioo_subset_Icc_self (tm.inside j))) hc step hw₀ hw₁ hv hb (he k)
    (hsm.1 k) hl (hL k) (hvar k) (le_max_left _ _) (hg₀ k) hslope (read i k)
    ((hj i).2.2.trans (le_max_of_le_right (le_max_left _ _))) hfit (hop k)
    hbs.le (hoff k) hab.le ((hj i).1.trans (le_max_left _ _)) hf hests)
end SingleControl.SignedRealization
