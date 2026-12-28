module
public import SingleControl.TraceTransportLaunch

/-! # Exact one-cut survival of the physical packet rectangles -/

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

theorem selected_at [Live I B j U] {w : Wall L q.levels} {A₁ : List (Action w f Ω)}
    (hw : SignedRealization.Realizes I B K R h 0 M₁ (l*T^7/4/8) ε W A₁)
    (hc : SignedRealization.CutTest dom m B q.levels K R h M₁ M₂ T 1 ε σ)
    (hmodel : One (q.data e j) K τ l Q M T ε W)
    (hk : K ⊆ q.levels) (hv : v ∈ K) (hd : d ∈ Ioc 0 (R/8)) (hd' : d ∈ Ioc 0 σ)
    (hbox : SignedRealization.OnBox τ l Q T (position B i h v d)) :
    let z := Signed.forward_waves A₁ (site B i v d)
    (z ∈ Cut.initial m.flow Ω (T*h) ↔ (q.data e j).W i) ∧
    ((q.data e j).W i → OnBranch B q.levels i R h (m.flow.Φ (T*h) z)
      {p | |p.2-1| ≤ T*(M+1)}) := by
  obtain ⟨z,hz,k,hk'⟩ := hbox
  have h₀ := hmodel i v hv z hz k
  rw [← hk'] at h₀
  obtain ⟨hm,y,hy,hs,hl⟩ := hw.forward hv hd (by simp) (SignedRealization.OnBranch.site B i h
    (hk hv) hd) h₀
  obtain ⟨hn,hc'⟩ := hc.at_one hv hd' hm hy
  have hlive (h : (q.data e j).W i) := hc' _ (by norm_num : (0:ℝ) < 1/2) _ (hs h)
  exact ⟨⟨fun h => Classical.byContradiction fun h' => hn (hl h') h,fun h => (hlive h).1⟩,
    fun h => (hlive h).2⟩

theorem selected_rects [Live I B j U] (a : Aligned f c θ)
    (band : CollarWave.Band f Ω E δ R) (m : Cut.OutwardLift p Y)
    (hk : K ⊆ q.levels) (hc : IsCompact K) (hY : ProfileLift p Y)
    (hT : 0 < T) (hl : 0 < l) (he : 0 < ε)
    (hmodel : One (q.data e j) K τ l Q M T ε W) :
    ∀ᶠ h : ℝ in 𝓝[>] 0,
      let A := W.map (q.run e a band h)
      SignedRealization.SelectedRects B q.levels K (q.data e j).W R h T τ l Q (M+1)
        (Signed.forward_waves A ⁻¹' Cut.initial m.flow Ω (T*h))
        (m.flow.Φ (T*h) ∘ Signed.forward_waves A) := by
  have h₀ := q.sub.trans e.inside
  obtain ⟨M₁,_,hw⟩ := q.realizes e a band hk hc W le_rfl
    (by positivity : 0 < l*T^7/4/8) he
  obtain ⟨_,_,σ,hσ,hf⟩ := SignedRealization.cut_test I a band isOpen_Ioo h₀ hc hk dom hY m hT
    zero_lt_one he M₁
  filter_upwards [hw,hf,Ioo_mem_nhdsGT hσ,Ioo_mem_nhdsGT
    (by linarith [band.positive] : 0 < R/8)] with h hw' hf' ht₁ ht
  dsimp only
  intro i v hv d hd hd' hbox
  exact TraceTransport.selected_at hw' hf' hmodel hk hv ⟨hd,hd'.trans ht.2.le⟩ ⟨hd,hd'.trans ht₁.2.le⟩ hbox

end SingleControl.TraceTransport
