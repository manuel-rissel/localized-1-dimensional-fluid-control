module

public import SingleControl.PulseCommonMesh
public import SingleControl.PulseCompactInputs
public import SingleControl.PulseCorrection

/-!
# Uniform terminal estimate for one common physical train

The parameter space can contain independent compact sets of background
controls and physical data. The pulse program sees only their continuous
projection to its parameter space.
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Cartesian
open Set Filter Topology MeasureTheory
open LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Cone.Rough

set_option maxHeartbeats 1500000

variable {L δ x y T Δ C K M b A₀ B₀ ε : ℝ} {m : ℕ} {A E Γ : Set Plane} {f : Frame L}
  {Y : Plane → Plane} {φ : Fin m → ℝ → ℝ}
  {P : Type} [TopologicalSpace P] {S : Type} [TopologicalSpace S] [CompactSpace S]
  {B : Program P m} {k : S → P} {a : S → Inputs (interior A) T}
  {z : S → X (interior A)} {lift : H (interior A)}
  {l : VelocityInterpolation (interior A) K}

theorem Tube.uniform_terminal (tube : Tube f A E δ) (dom : Domain (interior A) Γ)
    (hY : ContDiff ℝ (⊤ : ℕ∞) Y)
    (hφ : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (φ j)) (hper : ∀ j, Function.Periodic (φ j) L)
    (hs : ∀ s, Solvable f A Y (B.data (k s)) φ δ)
    (hg : ∀ j, Continuous (fun a : P × ℝ => B.g a.1 j a.2))
    (hk : Continuous k) (ha : Inputs.Family a) (hr : ∀ s, (a s).Admissible b B₀)
    (hz : Continuous z) (he : ∀ s, Target tube Y φ (B.data (k s)) x y l (a s) (z s))
    (hx : 0 ≤ x) (hb : 0 < b) (hy : y < b) (ht : b < T) (hΔ : T-Δ ≤ x)
    (hc : 0 ≤ C) (hm : 0 ≤ M) (h₀ : 0 ≤ A₀) (hε : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ (hh : 0 < h) (n : ℕ), x+n*h = y →
      ∀ (s : S) (ω : Scalar (interior A)),
      Observed dom f Y φ lift A₀ C M x (B.data (k s)) n h hh (a s) ω →
      ‖reconstruction dom.curl_bijective ω - z s‖ < ε := by
  obtain ⟨X₀,R,hR,hop,hu,hF⟩ := ha.bounded
  obtain ⟨D,hD⟩ := uniform_correction (lift := lift) (f := f) (Y := Y) (φ := φ)
    dom B l (hb.le.trans ht.le) hx hΔ (hy.trans ht).le hc hm h₀ hR B₀ X₀
  let Q (h : ℝ) (hh : 0 < h) (n : ℕ) (s : S) (ω : Scalar (interior A)) :=
    Nonempty (Corrected dom f Y φ l lift Δ D x (B.data (k s)) n h hh (a s) ω)
  have hq := Tracks.uniform (x := x) (y := y) hε
    (ha.tracks.and (Tracks.rates (x := x) (y := y) B hk hg))
    Q (reconstruction dom.curl_bijective) hz (by
      intro u v h h' hh N hn hlim ω hω
      exact tube.subsequence dom hY hφ hper (hs v)
        (fun j => (hg j).comp (continuous_const.prodMk continuous_id)) h.2
        hx hb hy ht (fun n => hr (u n)) (hr v) h.1 hh hn hlim ω
        (fun n => Classical.choice (hω n)) (he v))
  filter_upwards [hD,hq] with h hd h'
  intro hh n hn s ω ho
  rw [← dist_eq_norm]
  exact h' hh n hn s ω (hd hh n hn (k s) (a s) ω (hr s).bounded (hop s) (hu s) (hF s) ho)

end SingleControl.Pulse.Cartesian
