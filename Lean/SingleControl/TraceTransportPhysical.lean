module
public import SingleControl.TraceTransportExecute

/-! # Uniform calibration after the single outward passage -/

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

/-- A certificate for a specified ordered transport and initial survivor
set. The same contraction works for all input vorticities. -/
structure Played (dom : Domain Ω Γ) (p : Densities c) (I : Law p) (Y : H Ω) (f : Frame L)
    (θ : ℝ) (B : Inlet.Band p t) (U K : Set ℝ) (C₀ : Inlet.Fibre p t → Prop)
    (R h T τ l Q M N duration : ℝ) (S : Set Plane) (G : Plane → Plane) : Prop where
  mask : SignedRealization.SelectedRects B U K C₀ R h T τ l Q M S G
  thin : Motion.Thin Ω S (N*h)
  passage : ∃ v : Cut.Passage Ω, SignedRealization.Execution dom p I Y S G v h N duration
  selects : ∀ {ι : Type} {g : ι → ℝ → ℝ} {μ : ℝ → ℝ},
    SignedRealization.Labels f θ B K C₀ τ T h g μ → (∀ s, |μ s| ≤ N) → (∀ s, |f.k s| ≤ N) →
    Calibration.Selection f (closure Ω) S G T h (T^6*h) N g μ

variable {C₀ : Inlet.Fibre p t → Prop} {S : Set Plane} {G : Plane → Plane} {H₁ : ℝ}

theorem Played.physical (hp : Played dom p I Y f θ B U K C₀ R h T τ l Q M N d S G) :
    Nonempty (SignedRealization.Physical dom p I Y f θ B K C₀ τ T h N d) := by
  obtain ⟨v,hv⟩ := hp.passage
  exact ⟨S,G,v,hv,hp.thin,hp.selects⟩

theorem Played.impulse (hp : Played dom p I Y f θ B U K C₀ R h T τ l Q M N d S G) :
    SignedRealization.Impulse dom p Y I S G d := by
  obtain ⟨_,hv⟩ := hp.passage
  exact transports_impulse hv.transport hv.kick

theorem physical [Live I B j U] (o : OutsideData m q e a r₀)
    (band : CollarWave.Band f Ω E δ R) (hY : ProfileLift p Y)
    (hc : Cut.Clears m) (hcut : Cut.realizes m dom)
    (hN : 0 < N) (hn : q.MetricBound R N) (hk : K ⊆ q.levels) (hK : IsCompact K)
    (hl : 0 < l) (hM : 0 < M)
    (hbounds : ∀ i, ∀ v ∈ K, |deriv p.u (B.a i v)| ∈ Icc l Q)
    (hH : 1 ≤ H₁) (hm : m.A+(1+23*N) ≤ H₁) (hm' : ((M+1+1)/l+1) ≤ H₁)
    (hs : PacketCut.Scale τ l Q 1 q.m 1 (1/32) M T) (he : 0 < ε)
    (hmodel : One (q.data e j) K τ l Q M T ε W)
    (hw : SignedRealization.InverseTest I B q.levels (l*T^7/4) ε W) :
    ∀ᶠ h : ℝ in 𝓝[>] 0,
      let A := W.map (q.run e a band h)
      (∀ x ∈ Cut.initial m.flow (closure Ω) (T*h),
        SignedRealization.Clear dom p A ([] : Coeff I) h T (1+23*N) x) ∧
      Played dom p I Y f θ B q.levels K (q.data e j).W R h T τ l Q (M+1) H₁ (T*h)
        (Signed.forward_waves A ⁻¹' Cut.initial m.flow Ω (T*h))
        (m.flow.Φ (T*h) ∘ Signed.forward_waves A) := by
  have hT : T ∈ Ioo (0:ℝ) 1 := ⟨hs.pos,hs.small⟩
  have h₀ := TraceTransport.clear o band hY hc hN hn hs hl he hw
  have h₁ := TraceTransport.selected_rects a band m hk hK hY hs.pos hl he hmodel
  have h₂ := q.selection e a band hk hK hT hl (by positivity : 0 ≤ M+1) hm' hbounds τ
  filter_upwards [eventually_small,h₀,h₁,h₂] with h hh hclear hrect hsel
  obtain ⟨v,hv,ht⟩ := TraceTransport.execute (q := q) (e := e) (a := a) band hY hh.1 hcut
    hT hclear (by positivity) hH hm
  exact ⟨hclear,hrect,ht,⟨v,hv⟩,hsel hv.moves hrect⟩

end SingleControl.TraceTransport
