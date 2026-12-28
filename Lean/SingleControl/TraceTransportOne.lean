module
public import SingleControl.TraceTransportPhysical

/-! # One cut, including several branches of identical weight -/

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

/-- With one outward passage the exact surviving class is the entire
weight class. In particular this gives the required selection whenever
the weight and tuple classes agree. Both scale bounds and the interval
are fixed before choosing the words and the wavelength. -/
theorem one (q : SignedRealization.Window B U u) (e : SignedRealization.Persistent dom B F U)
    (a : Aligned f c θ) (band : CollarWave.Band f Ω E δ R) (hY : ProfileLift p Y)
    (j : Inlet.Fibre p t) [Live I B j U] (hτ : 0 < τ) (ha : 2*τ < Real.pi) :
    ∃ (m : Cut.OutwardLift p Y) (L₀ L₁ l Q M H₁ N : ℝ),
      u ∈ Ioo L₀ L₁ ∧ 0 < l ∧ 0 < Q ∧ 0 < M ∧ 1 ≤ H₁ ∧ 0 < N ∧
      let K := Icc L₀ L₁
      K ⊆ q.levels ∧ (∀ i, ∀ v ∈ K, |deriv p.u (B.a i v)| ∈ Icc l Q) ∧
      (∀ s, |f.k s| ≤ H₁) ∧ 1/l ≤ H₁ ∧
      ∀ᶠ T : ℝ in 𝓝[>] 0, ∃ W : List (Leg q.levels), ∀ᶠ h : ℝ in 𝓝[>] 0,
        let A := W.map (q.run e a band h)
        (∀ x ∈ Cut.initial m.flow (closure Ω) (T*h),
          SignedRealization.Clear dom p A ([] : Coeff I) h T (1+23*N) x) ∧
        Played dom p I Y f θ B q.levels K (q.data e j).W R h T τ l Q M H₁ (T*h)
          (Signed.forward_waves A ⁻¹' Cut.initial m.flow Ω (T*h))
          (m.flow.Φ (T*h) ∘ Signed.forward_waves A) := by
  let := Classical.choice (finite_branches B)
  obtain ⟨m,hcut,hc,k,hk⟩ := Signed.cleared_cut dom hY
  obtain ⟨r₀,_,⟨o⟩⟩ := SignedRealization.outside_data hk q e a band
  obtain ⟨l,hl,Q,hQ,hb⟩ := q.slopes (e := e)
  obtain ⟨M₀,hM₀⟩ := q.bounded e
  obtain ⟨L₀,L₁,M,h₀,h₁,hM,hlev,hw⟩ := one_cut (q.data e j) hM₀ hτ ha hl hQ
  have hsub : Icc L₀ L₁ ⊆ q.levels := hlev.inside
  have hsl i v (hv : v ∈ Icc L₀ L₁) := hb i v (Ioo_subset_Icc_self (hsub hv))
  obtain ⟨N,hN,hn⟩ := q.metric (e := e) (a := a) R band.positive
  obtain ⟨C,_,hC⟩ := Pulse.Cylinder.periodic_bound f.length f.ck f.periodK
  let D := max (max 1 (1/l)) C
  let H₁ := max D (max (m.A+(1+23*N)) ((M+1+1)/l+1))
  have h₂ : 1 ≤ H₁ := ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)
  have h₃ : 1/l ≤ H₁ := ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)
  have h₄ : C ≤ H₁ := (le_max_right _ _).trans (le_max_left _ _)
  have h₅ : m.A+(1+23*N) ≤ H₁ := (le_max_left _ _).trans (le_max_right _ _)
  have h₆ : ((M+1+1)/l+1) ≤ H₁ := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨m,L₀,L₁,l,Q,M+1,H₁,N,⟨h₀,h₁⟩,hl,hQ,by positivity,h₂,hN,hsub,hsl,
    fun s => (hC s).trans h₄,h₃,?_⟩
  filter_upwards [hw] with T ht
  obtain ⟨ε,he,W,hW,hi⟩ := ht.2.exists
  exact ⟨W,TraceTransport.physical o band hY hc hcut hN hn hsub isCompact_Icc
    hl hM hsl h₂ h₅ h₆ ht.1 he.pos hW hi⟩

end SingleControl.TraceTransport
