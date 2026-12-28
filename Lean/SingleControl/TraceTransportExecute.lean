module
public import SingleControl.TraceTransportMask

/-! # Single-cut clearance, displacement and contraction -/

@[expose] public noncomputable section
namespace SingleControl.TraceTransport
open Set Filter Topology LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff

open SingleControl.CollarWave SingleControl.SignedRealization
open SingleControl.Pulse.Cartesian SingleControl.Cone.Rough
open WavePacket WavePacket.Word Planar.ArcControl

variable {L R δ h d θ t s u : ℝ} {Ω Γ E : Set Plane} {f : Frame L} {U K : Set ℝ}
  {c : Arcs Ω Γ} {p : Densities c} {B : Inlet.Band p t}
  {C M N ε r : ℝ} {x y : Plane} {w : Wall L U}
  {dom : Domain Ω Γ} {I : Law p} {F : Finset (Probe I)}
  {Y : H Ω} {i : Inlet.Fibre p t} {T : ℝ}
  {q : SignedRealization.Window B U u} {e : SignedRealization.Persistent dom B F U} {j : Inlet.Fibre p t}
  {m : Cut.OutwardLift p Y} {κ σ v : ℝ} {a : Aligned f c θ} {band : Band f Ω E δ R}
  {W G' : List (Leg q.levels)}
  {l g Q α β μ τ ν σ₁ σ₂ σ₃ M₁ M₂ M₃ M₄ M₅ : ℝ}
  {b₀ : ↥F → ℝ} {A₁ A₂ : List (Action w f Ω)}
  {r₀ : ℝ} {o : OutsideData m q e a r₀}

theorem clear (o : OutsideData m q e a r₀)
    (band : CollarWave.Band f Ω E δ R) (hY : ProfileLift p Y) (hc : Cut.Clears m)
    (hN : 0 < N) (hn : q.MetricBound R N)
    (hs : PacketCut.Scale τ l Q 1 q.m 1 (1/32) M T) (hl : 0 < l) (he : 0 < ε)
    (hw : SignedRealization.InverseTest I B q.levels (l*T^7/4) ε W) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ x ∈ Cut.initial m.flow (closure Ω) (T*h),
      SignedRealization.Clear dom p (W.map (q.run e a band h)) ([] : Coeff I)
        h T (1+23*N) x := by
  have ht := hs.pos
  have hκ : l*T^7/4 ∈ Ioo (0:ℝ) 1 :=
    ⟨by positivity,by linarith [hs.clear,hs.low]⟩
  have hf : l*T^7/4 < 1*T*q.m := by
    linarith [hs.thin,hs.cut,show 0 < l*T^7 by positivity]
  have h₁ := SignedRealization.Window.clear o band hY hc zero_lt_one ht hκ hf he hN hn W hw
    ([] : Coeff I) (by simp) (SignedRealization.empty_probes dom B _ hκ.1 T) (by
      simp only [SignedRealization.travel,List.map_nil,List.sum_nil,zero_mul]
      exact (mul_pos o.middle.1 (mul_pos zero_lt_one ht)).le)
  rw [one_mul] at h₁
  exact h₁

theorem execute {A : List (Action (q.wall e a) f Ω)}
    (band : CollarWave.Band f Ω E δ R) (hY : ProfileLift p Y) (hh : 0 < h)
    (hcut : Cut.realizes m dom) (hT : T ∈ Ioo (0:ℝ) 1)
    (hc : ∀ x ∈ Cut.initial m.flow (closure Ω) (T*h),
      SignedRealization.Clear dom p A ([] : Coeff I) h T M x)
    (hM : 0 ≤ M) (hN : 1 ≤ N) (hm : m.A+M ≤ N) :
    let S := Signed.forward_waves A ⁻¹' Cut.initial m.flow Ω (T*h)
    let G := m.flow.Φ (T*h) ∘ Signed.forward_waves A
    ∃ v : Cut.Passage Ω, SignedRealization.Execution dom p I Y S G v h N (T*h) ∧
      Motion.Thin Ω S (N*h) := by
  obtain ⟨v,hv,hk⟩ := SignedRealization.first_kick (A := A)
    (a₀ := a) (B := B) (ho := isOpen_Ioo) (hi := q.sub.trans e.inside)
    hY band hcut (mul_pos hT.1 hh) (fun _ hx => (hc _ hx).wave)
  have hc' : ∀ x ∈ Cut.initial m.flow (closure Ω) (1*T*h),
      SignedRealization.Clear dom p A ([] : Coeff I) h T M x := by rwa [one_mul]
  have he := calibrated_moves hv band.regular hN (h := h) (fun x hx => by
    have hdist := SignedRealization.wave_distance
      (α := 1) ⟨zero_lt_one,le_rfl⟩ hT hh hc' (x := x) (by rw [one_mul]; exact hx)
    rw [one_mul] at hdist
    exact hdist.trans (mul_le_mul_of_nonneg_right hm hh.le))
  refine ⟨v,⟨hv,hk,he.1,he.2,transported hv dom.isOpen⟩,?_⟩
  intro x hx
  by_contra! hn
  have hb := Signed.ball_inside hx.1 hn
  exact hx.2 (SignedRealization.waves_deep hh hM ⟨hT.1,hT.2.le⟩ hc
    ((Metric.closedBall_subset_closedBall (mul_le_mul_of_nonneg_right hm hh.le)).trans hb))

end SingleControl.TraceTransport
