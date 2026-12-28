module
public import SingleControl.TraceTransportDepth

/-! # Packet heights and transport of the old fluid -/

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


open MeasureTheory

variable {S : Set Plane} {G : Plane → Plane} {C₀ : Inlet.Fibre p t → Prop}

theorem Played.old_fluid (hp : Played dom p I Y f θ B U K C₀ R h T τ l Q M N d S G) :
    (∀ x ∈ Ω \ S, Metric.infDist x (frontier Ω) ≤ N*h) ∧
    (∀ x ∈ S, dist (G x) x ≤ N*h) ∧
    ∃ D ⊆ Ω, MeasurePreserving G (volume.restrict S) (volume.restrict D) ∧
      ∃ Z : Scalar Ω →L[ℝ] Scalar Ω, ‖Z‖ ≤ 1 ∧ Mesh.Kick dom c Y I.φ Z (-d) d ∧
        ∀ z : Scalar Ω, (∀ᵐ x ∂volume.restrict S, Z z (G x) = z x) ∧
          (∀ᵐ x ∂volume.restrict Ω, x ∉ D → Z z x = 0) := by
  obtain ⟨v,hv⟩ := hp.passage
  exact ⟨hp.thin,fun x hx => by rw [dist_eq_norm]; exact hv.moves.bound _ hx,
    v.active,hv.step.target,hv.step.area,_,v.op_norm dom.isOpen,hv.kick,
    fun z => ⟨(hv.acts z).transported,(hv.acts z).discarded⟩⟩

/-- The output depth is measured along the final physical normal,
with the slope evaluated at the *initial* label. The constant in the
error bound is fixed before the angle and wavelength. -/
theorem height (a : Aligned f c θ) (band : CollarWave.Band f Ω E δ R)
    (q : SignedRealization.Window B U u) (e : SignedRealization.Persistent dom B F U)
    (hk : K ⊆ q.levels) (hM : 0 < M) :
    ∃ D > 0, ∀ T ∈ Ioo (0:ℝ) 1, ∀ᶠ h : ℝ in 𝓝[>] 0,
    ∀ {S : Set Plane} {G : Plane → Plane} {d : ℝ} {C₀ : Inlet.Fibre p t → Prop} {τ l Q : ℝ},
      Played dom p I Y f θ B q.levels K C₀ R h T τ l Q M N d S G →
      (∀ i, ∀ v ∈ K, |deriv p.u (B.a i v)| ∈ Icc l Q) →
      ∀ i, ∀ v ∈ K, (∃ k : ℤ, |v/h - k*(2*Real.pi)| ≤ τ) → ∀ A ∈ Icc T (1/T),
      let x := site B i v (T^6*h*A)
      (x ∈ S ↔ C₀ i) ∧
      (C₀ i → ∃ v' ∈ q.levels, ∃ d' ∈ Ioo 0 (R/4), site B i v' d' = G x ∧
        |d' - h*(1/|deriv p.u (B.a i v)|)| ≤ D*T*h) := by
  obtain ⟨l₀,hl₀,_,_,hb⟩ := q.slopes (e := e)
  refine ⟨M/l₀+1,by positivity,?_⟩
  intro T hT
  have hR : 0 < R/4 := by linarith [band.positive]
  filter_upwards [reciprocal_control a band q e hT.1 N,Ioo_mem_nhdsGT hR] with h hr hh
  intro S G d C₀ τ l Q hp hs i v hv hphase A hA
  obtain ⟨hd,hd',hbox⟩ := SignedRealization.on_box hT hh.1 hA (hs i v hv) hphase
  obtain ⟨hin,hout⟩ := hp.mask i _ hv _ hd hd' hbox
  refine ⟨hin,fun hi => ?_⟩
  obtain ⟨v',hv',d',hd₁,he,hpos⟩ := hout hi
  obtain ⟨_,hv₀⟩ := hp.passage
  have hv₁ := hr hv₀.moves i _ (hk hv) _ ⟨hd,hd'.trans_lt hh.2⟩ (hin.mpr hi) _ hv' _ hd₁ he
  exact ⟨v',hv',d',hd₁,he,depth_estimate hh.1 hT.1 hl₀ hM.le
    (hb i _ (Ioo_subset_Icc_self hv')).1 hv₁ hpos⟩

end SingleControl.TraceTransport
