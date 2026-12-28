module
public import SingleControl.SignedRealizationClock

/-! # Uniform measured trials with the actual vorticity law -/

@[expose] public noncomputable section
namespace SingleControl.SignedRealization

section
open SingleControl.CollarWave SingleControl.Signed
open SingleControl.Clock
open Set Filter Topology MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse SingleControl.Pulse.Cartesian SingleControl.Cone.Rough
open Planar.ArcControl SingleControl.Cone.Passive SingleControl.CollarWave
open SingleControl.WavePacket.Word SingleControl.Signed SingleControl.Separate

def Attempts : Prop :=
  ∀ {A E Γ : Set Plane} {dom : Domain (interior A) Γ}
    {c : Arcs (interior A) Γ} {p : Densities c} {I : Law p}
    {L δ t u τ T M N α gain lo hi B J O R D : ℝ}
    {K U : Set ℝ} {b ψ : ℝ → ℝ} {f : Frame L}
    {tube : Tube f A E δ} {v₀ : Setup f c p I.φ}
    {B₀ : Inlet.Band p t} {j : Inlet.Fibre p t} [Live I B₀ j U]
    {F : Finset (Probe I)} {e : Persistent dom B₀ F U} {q : Window B₀ U u}
    {a : Aligned f c v₀.θ} {band : Band f (interior A) E δ R}
    {prep : Calibration.Preparation b} {m : Cut.OutwardLift p v₀.Y₀}
    {b₀ : ↥F → ℝ}
    {S a₀ b₁ s K₁ η ε : ℝ} (l₀ : VelocityInterpolation (interior A) K₁)
    {K₃ P : Type} [TopologicalSpace K₃] [CompactSpace K₃] [T2Space K₃]
    [TopologicalSpace P] [CompactSpace P] [T2Space P]
    (X : C(K₃,Solenoidal (interior A))) (F₀ : C(K₃,Reset.Drive (interior A) S))
    {α₀ β₀ : P → ℝ → ℝ} {I₀ : Set ℝ} {U₀ : P → Lp ℝ 2 (time S)}
    (W G : List (Leg q.levels)),
    GridPlan tube v₀ a band q e j m K α b₀ τ M N prep ψ gain lo hi B J O →
    0 ≤ D → 0 < T → 0 < η → 0 < ε → 0 < a₀ → a₀ < b₁ → b₁ < s → s < S →
    Cone.Background S S I₀ α₀ → Continuous (fun z : P × ℝ => β₀ z.1 z.2) →
    1 ≤ O → (∀ k, ∀ t ∈ Icc 0 S, |β₀ k t| ≤ O) → (∀ k t, s ≤ t → α₀ k t = 0) →
    (∀ k, ⇑(U₀ k) =ᵐ[time S]
      α₀ k + netCost a₀ b₁ ((α+1)*T*gain) (T^6*gain) b • refund a₀) →
    2*netCost a₀ b₁ ((α+1)*T*gain) (T^6*gain) b < η/2 →
    ∃ (κ C₀ C₁ C₂ R₁ R₂ : ℝ) (err : ℝ → ℝ),
      0 ≤ R₁ ∧ 0 ≤ R₂ ∧ Tendsto err (𝓝[>] 0) (𝓝 0) ∧
      ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ n : ℕ, (n:ℝ)*h = b₁-a₀ →
      ∀ g : GridTrial tube v₀ a band q e j m K α b₀ τ M N prep ψ gain lo hi B J O W G T D h,
      ∃ σ : Fin n → Pulse.Slot, Timing S a₀ b₁ h ((T^6*gain)*h) σ ∧
        Nonempty (Calibration.Attempt dom l₀ s (1/4) κ C₀ C₁ C₂ R₁ R₂ h (-(T^6*gain)*Pulse.mass b)
          σ X F₀ v₀.q v₀.Y₀ I.φ α₀ β₀ U₀ g.Q g.packet η ε (err h))

end

section
open SingleControl.CollarWave SingleControl.Signed
open SingleControl.Clock
open Set Filter Topology MeasureTheory
open LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse SingleControl.Pulse.Cartesian
open SingleControl.Pulse.Cartesian.SlotEnergy
open SingleControl.Cone.Rough
open scoped ContDiff

open Planar.ArcControl SingleControl.JointWall SingleControl.Signed
open SingleControl.Cone.Passive
open SingleControl.Pulse.Cartesian.LocalPath (sampleFactor)
open SingleControl.Calibration (scaled scaled_eq Measured Channel Attempt)

theorem attempts : Attempts := by
  intro A E Γ dom c p I L δ t u τ T M N α gain lo hi B J O R D K U w ψ f
    tube v₀ B₀ j _ F e q a band prep m b₀ S a₀ b₁ s K₁ η ε l₀ K₃ P _ _ _ _ _ _ X F₀
    α₀ β₀ I₀ U₀ W G plan hD hT hη hε ha hab hbs hs hA hd _ hβ hoff hU hsmall
  let R₀ := T^6*gain
  have hG := plan.gain_pos
  have hr : 0 < R₀ := mul_pos (pow_pos hT 6) hG
  let d := netCost a₀ b₁ ((α+1)*T*gain) R₀ w
  have hS := ((ha.trans hab).trans hbs).trans hs
  have hsm : SmoothFamily α₀ := ⟨fun k => (hA.valid k).smooth,hA.joint⟩
  obtain ⟨H,hH,hα⟩ := hsm.uniform S
  obtain ⟨limit,hl,hl₀⟩ := levels_bounded a₀ d H S hH
  obtain ⟨Y₀,hY,hy⟩ := Calibration.profile_bound v₀.lift dom
  obtain ⟨slope,hslope⟩ := v₀.smooth_lift dom
  obtain ⟨M₁,_,hj⟩ := data_bounds X F₀
  obtain ⟨M₂,_,hm⟩ := derivative_bound
  let X₀ := max 1 (max M₁ (S*H+H*(4*M₂)))
  let C := max D (max Y₀ (max (limit*Y₀) (max R₀ (R₀*mass w))))
  have hdc : D ≤ C := le_max_left _ _
  have hc := hD.trans hdc
  have hYC : Y₀ ≤ C := le_max_of_le_right (le_max_left _ _)
  have hlC : limit*Y₀ ≤ C := le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  have hrC : max R₀ (R₀*mass w) ≤ C :=
    le_max_of_le_right (le_max_of_le_right (le_max_right _ _))
  let C₂ := limit*Y₀*‖curl (interior A)‖
  let N₀ := max M₁ (wallCost dom S limit M₁ v₀.q)
  let budget := sampleBudget dom v₀ limit slope C S X₀
  let κ := sampleFactor (1/4) budget
  have hk : 0 ≤ κ := by unfold κ sampleFactor; positivity
  have hc₂ : 0 ≤ C₂ := by unfold C₂; positivity
  obtain ⟨C₁,R₁,R₂,hl₁,hl₂,hest⟩ := estimates dom l₀ hS.le
    (show (0:ℝ) < 1/4 by positivity) hk hc hc₂ N₀
  obtain ⟨err,herr,hclose⟩ := level_limit a₀ b₁ R₀ d hA hU
  refine ⟨κ,C,C₁,C₂,R₁,R₂,err,hl₁,hl₂,herr,?_⟩
  filter_upwards [fine_clock hr hsmall H C a₀ b₁,hest,Mesh.fine_small dom (1/4) budget hc]
    with h hclock hests hfit
  intro n hn g
  obtain ⟨hh,hw,step,small⟩ := hclock
  have tm := Clock.timing ha (hbs.trans hs) hn hh (mul_pos hr hh) hw
  let σ := grid n a₀ h (mul_pos hr hh)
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
  have htest := g.timed_trial (β := β₀) plan hT tm hA hd hβ hH hB hη
    (show 0 < ε/3 by positivity) (small n hn).2 X F₀
  refine htest.elim fun Z hz => hz.elim fun g₁ hg => hg.elim fun g₀ hgg => ?_
  obtain ⟨trial,hg₀,he,read⟩ := hgg
  refine ⟨σ,tm,⟨Z,trial,fun x => r x.2,fun x => hclose tm x.2 _ (hr' x.2),
    fun x => A' x.2,fun x => op x.2,?_⟩⟩
  rintro ⟨i,k⟩
  have hw₀ := mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hrC) hh.le
  have hw₁ : R₀*h*mass w ≤ C*h := by
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hrC) hh.le
  have hv := channel_speed (hdiff k).continuous hl (hL k) hy hlC
  have hb : ∀ᵐ x ∂volume.restrict (interior A), ‖v₀.Y₀ x‖ ≤ C :=
    hy.mono (fun _ h => h.trans hYC)
  have hf : ‖Cone.Rough.wallLoad dom 1 (F₀ i) (scaled v₀.q (r k))‖ ≤ N₀ :=
    (wall_size dom (hj i).2.1 (hr' k) (hL k)).trans (le_max_right _ _)
  exact Classical.choice (Timing.measured (β := β₀ k) (d := d) g.source tm
    (g.estimates C hdc).toPacketPassage (by unfold R₀; rw [mul_assoc])
    (fun j => hβ k _ (Ioo_subset_Icc_self (tm.inside j))) hc step hw₀ hw₁ hv hb (he k)
    (hsm.1 k) hl (hL k) (hvar k) (le_max_left _ _) (hg₀ k) hslope (read i k)
    ((hj i).2.2.trans (le_max_of_le_right (le_max_left _ _))) hfit (hop k)
    hbs.le (hoff k) hab.le ((hj i).1.trans (le_max_left _ _)) hf hests)

end

section
open SingleControl.CollarWave SingleControl.Signed
open SingleControl.Calibration
open Set Real Filter Topology MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse SingleControl.Pulse.Cartesian SingleControl.Cone.Rough
open scoped InnerProductSpace

open Planar.ArcControl

open Signed CollarWave Cone.Passive Separate MeasureTheory
open SingleControl.WavePacket SingleControl.WavePacket.Word

def Clocked : Prop :=
  ∀ {A E Γ : Set Plane} {dom : Domain (interior A) Γ}
    {c : Arcs (interior A) Γ} {p : Densities c} {I : Law p}
    {L δ R t u τ : ℝ} {f : Frame L} {B₀ : Inlet.Band p t}
    {U : Set ℝ} {F : Finset (Probe I)}
    {q : Window B₀ U u} {e : Persistent dom B₀ F U} {j : Inlet.Fibre p t} [Live I B₀ j U]
    {ψ : ℝ → ℝ} {tube : Tube f A E δ} {v₀ : Setup f c p I.φ}
    {a : Aligned f c v₀.θ} {band : Band f (interior A) E δ R}
    {b : ℝ → ℝ} {prep : Preparation b}
    {m : Cut.OutwardLift p v₀.Y₀} {K : Set ℝ} {α : ℝ} {b₀ : ↥F → ℝ}
    {M N gain lo hi B J O : ℝ},
    GridPlan tube v₀ a band q e j m K α b₀ τ M N prep ψ gain lo hi B J O →
    ∀ {S η ε H : ℝ} (l : VelocityInterpolation (interior A) H),
    0 < S → 0 < η → 0 < ε →
    ∀ {K₀ P : Type} [TopologicalSpace K₀] [CompactSpace K₀] [T2Space K₀]
      [TopologicalSpace P] [CompactSpace P] [T2Space P]
      (X : C(K₀,Solenoidal (interior A))) (drive : C(K₀,Reset.Drive (interior A) S))
      (A₀ D : P → ℝ → ℝ) {I₀ J₀ : Set ℝ} {a₀ a₁ s : ℝ},
    Cone.Background S S I₀ A₀ → Cone.Background S S J₀ D →
    Continuous (fun x : P × ℝ => D x.1 x.2) → 1 ≤ O →
    (∀ y, ∀ t ∈ Icc 0 S, |D y t| ≤ O) →
    0 < a₀ → a₀ < a₁ → a₁ < s → s < S →
    I₀ ∪ J₀ ⊆ Ioo a₀ a₁ →
    ∀ {W G : List (Leg q.levels)} {T D₀ : ℝ},
    0 < T → 0 ≤ D₀ → 2 * Clock.netCost a₀ a₁ ((α+1)*T*gain) (T^6*gain) b < η/2 →
    ∀ (U₀ : P → Lp ℝ 2 (time S)),
    (∀ k, ⇑(U₀ k) =ᵐ[time S] A₀ k +
      Clock.netCost a₀ a₁ ((α+1)*T*gain) (T^6*gain) b • Clock.refund a₀) →
    ∃ (κ C₀ C₁ C₂ R₁ R₂ : ℝ) (err : ℝ → ℝ), 0 ≤ R₁ ∧ 0 ≤ R₂ ∧ Tendsto err (𝓝[>] 0) (𝓝 0) ∧
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ n : ℕ, (n:ℝ)*h = a₁-a₀ →
      ∀ g : GridTrial tube v₀ a band q e j m K α b₀ τ M N prep ψ gain lo hi B J O W G T D₀ h,
      ∃ σ : Fin n → Slot, Clock.Timing S a₀ a₁ h ((T^6*gain)*h) σ ∧
        Nonempty (Attempt dom l s (1/4) κ C₀ C₁ C₂ R₁ R₂ h (-(T^6*gain)*Pulse.mass b) σ X drive
          v₀.q v₀.Y₀ I.φ A₀ D U₀ g.Q g.packet η ε (err h))

end

section
open SingleControl.CollarWave SingleControl.Signed
open Set Filter Topology

theorem clocked (build : Attempts) : Clocked := by
  intro A E Γ dom c p I L δ R t u τ f B₀ U F q e j _ ψ tube v₀ a band b prep m K α b₀
    M N gain lo hi B J O plan S η ε H l _ hη hε K₀ P _ _ _ _ _ _ X drive A₀ D I₀ J₀
    a₀ a₁ s hA _ hD hO hD' ha h₁ hb hs hi W G T D₀ hT hD₀ hc U₀ hU
  have hoff (k : P) (t : ℝ) (ht : s ≤ t) : A₀ k t = 0 :=
    image_eq_zero_of_notMem_tsupport (fun hv =>
      (hb.le.trans ht).not_gt (hi (Or.inl (hA.common k hv))).2)
  exact build l X drive W G plan hD₀ hT hη hε ha h₁ hb hs hA hD hO hD' hoff hU hc

/-- A common finite clocked family for every sufficiently fine mesh,
with the actual vorticity estimates and the prescribed primitive budget. -/
theorem physical_clock : Clocked := clocked attempts

end

end SingleControl.SignedRealization
