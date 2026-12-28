module
public import SingleControl.ConeFrameEffective
public import SingleControl.PulseOrdinaryTerminal

/-! # Terminal identification for the single-profile auxiliary packet trains -/

@[expose] public noncomputable section
namespace SingleControl.Cone.Rough
open Set LocalizedBoundary LocalizedBoundary.Spatial MeasureTheory Filter Topology
open scoped InnerProductSpace ContDiff
open Planar.ArcControl SingleControl.Pulse SingleControl.Pulse.Cartesian
set_option maxHeartbeats 1600000

variable {L δ : ℝ} {f : Frame L} {A E Γ : Set Plane} {c : Arcs (interior A) Γ}
  {dom : Domain (interior A) Γ}
variable {θ : ℝ} {p : Densities c} {φ : ℝ → ℝ} {Y : Plane → Plane}
  {m : ℕ} {d : ListData m}

section
variable {Ω : Set Plane} {c : Arcs Ω Γ} {T b : ℝ} {Y₀ : H Ω}
  {q : Signals c T} {α : ℝ → ℝ}
  {R : ℝ → Scalar Ω →L[ℝ] H Ω}
  {B : V Ω T →L[ℝ] Load Ω T}

theorem JointTrace.zero (hq : JointTrace c φ α q) :
    ∀ᵐ t ∂time T, α t = 0 → q t = 0 := by
  filter_upwards [hq] with t ht
  intro ht'
  apply Lp.ext
  filter_upwards [ht,Lp.coeFn_zero ℝ 2 (Inlet.ds c)] with y hy hy'
  rw [hy,ht',zero_mul,hy',Pi.zero_apply]

theorem JointTrace.bodyOnly (hq : JointTrace c φ α q)
    (h : Domain Ω Γ) (f : Lp (H Ω) 2 (time T))
    (hl : Multiplies T (fun t => α t • Y₀) R) (ht : Transported B R)
    (hb : 0 ≤ b) (hα : ∀ t ∈ Icc b T, α t = 0) (w : V Ω T) :
    BodyOnly b (Rough.wallLoad h 1 f q + B w) f := by
  have he : ∀ᵐ t ∂time T, t ∈ Icc b T →
      (Rough.wallLoad h 1 f q + B w : Load Ω T) t = testPair (val Ω) (f t) := by
    filter_upwards [wall_off ht hl w f (wallSignal h c T q) 1,
      wallSignal_ae h q,hq.zero] with t ht hw hz
    intro hbt
    exact ht (by rw [hα t hbt,zero_smul]) (by rw [hw,hz (hα t hbt),map_zero])
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_left hb) he,
    ae_restrict_mem measurableSet_Icc] with t ht hb using ht hb

end

/-- The harmonic field and inlet trace admit simultaneous Cartesian
representatives in the same chart as the passive packet equation. -/
theorem profile_coordinates (tube : Tube f A E δ)
    (h : Domain (interior A) Γ) (p : Densities c) :
    ∃ (θ : ℝ) (Y₀ : H (interior A)) (Y : Plane → Plane),
      AlignedFrame f c θ ∧ ProfileLift p Y₀ ∧ ContDiff ℝ ∞ Y ∧
      ⇑Y₀ =ᵐ[volume.restrict (interior A)] (fun x => vector (Y x)) ∧ InletFlux p Y := by
  obtain ⟨θ,hθ⟩ := align_frame tube h c
  obtain ⟨Y₀,hY₀⟩ := harmonic_lift h p
  obtain ⟨Y,hY,he,hf⟩ := hY₀.cartesian h
  exact ⟨θ,Y₀,Y,hθ,hY₀,hY,he,hf⟩

variable {x y T Δ C K M b : ℝ} {N : ℕ → ℕ} {h : ℕ → ℝ}
  {Z : ℕ → ℝ → Scalar (interior A)} {l : VelocityInterpolation (interior A) K}
  {X₀ Y₀ : H (interior A)} {α : ℝ → ℝ} {body₀ : Lp (H (interior A)) 2 (time T)}
  {B : V (interior A) T →L[ℝ] Load (interior A) T}
  {R : ℝ → Scalar (interior A) →L[ℝ] H (interior A)}
  {g₀ g : Signals c T} {a : Fin m → Rough.BoundaryData c}

/-- Given the auxiliary train hypotheses, its graph-norm limit is the
solution driven by the single scalar background and precisely the sum
of the specified cone generators. Viscosity here is one. -/
theorem AlignedFrame.terminal (r : AlignedFrame f c θ) (tube : Tube f A E δ)
    (hY : ContDiff ℝ ∞ Y) (hflux : InletFlux p Y)
    (hφ : SingleControl.Inlet.Trace c φ)
    (hY₀ : ProfileLift p Y₀) (hα : Continuous α) (hoff : ∀ t ∈ Icc b T, α t = 0)
    (hl : Multiplies T (fun t => α t • Y₀) R) (hB : Transported B R)
    (hₐ : ∀ j, Generated p φ d j (a j)) (hg : ActiveSum d x y a g)
    (hg₀ : JointTrace c φ α g₀)
    (hs : Solvable f A Y d (fun _ => fullTrace f θ φ) δ)
    (hr : ∀ j, Continuous (d.rate j)) (hx : 0 ≤ x) (hb : 0 < b) (hy : y < b) (ht' : b < T)
    (h₀ : ∀ n, 0 < h n) (hn : ∀ n, x + N n * h n = y) (ht : Tendsto h atTop (𝓝 0))
    (q : ∀ n, Auxiliary dom T Δ (h n) C (d.slots (n := N n) x (h n) (h₀ n)) (Z n))
    (hvel : ∀ n, ∀ t ∈ Icc 0 T, ‖recover dom (Z n t)‖ ≤ C)
    (hW : ∀ n, (q n).W = (q 0).W) (hid : ∀ n, (q n).moved = (q n).old)
    (u : ∀ n, Fin (N n) × Fin m → Flow)
    (hu : ∀ᶠ n in atTop, ∀ i, ForSlot f A Y (fullTrace f θ φ) (d.slots x (h n) (h₀ n) i) (u n i))
    (hP : ∀ᶠ n in atTop, ∀ i, ⇑((q n).incoming i) =ᵐ[volume.restrict (interior A)]
      u n i (ListData.ending x (h n) i))
    (v : ℕ → V (interior A) T)
    (eq : ∀ n, (q n).Equation l X₀ (v n) (Rough.wallLoad dom 1 body₀ g₀+B (v n)))
    (hinit : X₀ ∈ Solenoidal (interior A))
    (hcurl : ∀ n, ‖(curl (interior A)).compLpL 2 (time T) (v n)‖ ≤ M) :
    ∃ (w : V (interior A) T) (W : ℝ → H (interior A)) (z : X (interior A)),
      Solution l 1 X₀ (fun t => α t • Y₀) body₀ (wallSignal dom c T (g₀+g)) w W ∧
      val (interior A) z = W T ∧
      Tendsto (fun n => reconstruction dom.curl_bijective (Z n T)) atTop (𝓝 z) := by
  obtain ⟨H,hH,hv⟩ := hY₀.velocity dom hα T
  have hfree := hg₀.bodyOnly dom body₀ hl hB hb.le hoff
  have he := tube.ordinary_terminal hY (fun _ => r.smooth hφ)
    (fun _ => fullTrace_periodic f θ φ) hs hr hx hb hy ht' hfree h₀ hn ht q hvel hW hid
    u hu hP v eq hinit (hB.bounded hl hv hH) hcurl
  refine he.elim ?_
  intro D hD
  refine hD.elim ?_
  intro G hG
  obtain ⟨w,W,z,hd,he,hw,hz,htz⟩ := hG
  exact ⟨w,W,z,⟨wallSignal_trace dom _,R,B,hl,hB,r.path dom hflux hφ hₐ hg hd he hw⟩,hz,htz⟩

end SingleControl.Cone.Rough
