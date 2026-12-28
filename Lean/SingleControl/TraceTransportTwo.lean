module
public import SingleControl.TraceTransportOne

/-! # Two ordered cuts and the physical mask for every tuple class -/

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

/-- The first cut, all probes and the final cut act in the indicated
order. The surviving class is exactly the full tuple class, even when
different classes have identical weight. -/
theorem two (q : SignedRealization.Window B U u) (e : SignedRealization.Persistent dom B F U)
    (a : Aligned f c θ) (band : CollarWave.Band f Ω E δ R) (hY : ProfileLift p Y)
    (j : Inlet.Fibre p t) [Live I B j U] (hτ : 0 < τ) (ha : 2*τ < Real.pi) :
    ∃ (m : Cut.OutwardLift p Y) (L₀ L₁ l Q M H₁ N α : ℝ) (b₀ : ↥F → ℝ),
      u ∈ Ioo L₀ L₁ ∧ 0 < l ∧ 0 < Q ∧ 0 < M ∧ 1 ≤ H₁ ∧ 0 < N ∧
      α ∈ Ioo (0:ℝ) 1 ∧ (∀ k, 0 < b₀ k) ∧
      let K := Icc L₀ L₁
      K ⊆ q.levels ∧ (∀ i, ∀ v ∈ K, |deriv p.u (B.a i v)| ∈ Icc l Q) ∧
      (∀ s, |f.k s| ≤ H₁) ∧ 1/l ≤ H₁ ∧
      ∀ᶠ T : ℝ in 𝓝[>] 0, ∃ W G : List (Leg q.levels), ∀ᶠ h : ℝ in 𝓝[>] 0,
        let A₁ := W.map (q.run e a band h)
        let A₂ := G.map (q.run e a band h)
        (∀ x ∈ Cut.initial m.flow (closure Ω) (α*T*h),
          SignedRealization.Clear dom p A₁ ([] : Coeff I) h T (1+23*N) x) ∧
        (∀ x ∈ Cut.initial m.flow (closure Ω) (T*h),
          SignedRealization.Clear dom p A₂ (SignedRealization.retreat b₀) h T (1+23*N) x) ∧
        Played dom p I Y f θ B q.levels K (q.data e j).C R h T τ l Q M H₁ ((α+1)*T*h)
          (SignedRealization.twoSurvivors dom m A₁ A₂ α b₀ T h)
          (SignedRealization.delivery dom m A₁ A₂ α b₀ T h) := by
  let := Classical.choice (finite_branches B)
  obtain ⟨m,hcut,hc,k,hk⟩ := Signed.cleared_cut dom hY
  obtain ⟨r₀,hr₀,⟨o⟩⟩ := SignedRealization.outside_data hk q e a band
  let g := q.m / 20
  have hg : 0 < g := by unfold g; linarith [q.positive]
  have hm : 10*g < q.m := by unfold g; linarith [q.positive]
  obtain ⟨l,hl,Q,hQ,hb⟩ := q.slopes (e := e)
  obtain ⟨D,hD,hprep⟩ := q.probe_budget e hg hr₀
  obtain ⟨M₀,hM₀⟩ := q.bounded e
  obtain ⟨α,b₀,r,M,ξ,L₀,L₁,hα,hb₀,h₀,h₁,hr,hw⟩ :=
    Edge.two_cuts (q.data e j) hM₀ hg hm zero_lt_one (fun _ => D) (fun _ _ _ => hD)
      hτ ha hl hQ
  have hpr := hprep b₀ hr.bp hb₀
  have hsub : Icc L₀ L₁ ⊆ q.levels := hr.lev.inside
  have hsl i v (hv : v ∈ Icc L₀ L₁) := hb i v (Ioo_subset_Icc_self (hsub hv))
  obtain ⟨N,hN,hn⟩ := q.metric (e := e) (a := a) R band.positive
  obtain ⟨C,_,hC⟩ := Pulse.Cylinder.periodic_bound f.length f.ck f.periodK
  let D' := max (max 1 (1/l)) C
  let H₁ := max D' (max (SignedRealization.moveBound m (1+23*N)) ((M+g+1)/l+1))
  have h₂ : 1 ≤ H₁ := ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)
  have h₃ : 1/l ≤ H₁ := ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)
  have h₄ : C ≤ H₁ := (le_max_right _ _).trans (le_max_left _ _)
  have h₅ : SignedRealization.moveBound m (1+23*N) ≤ H₁ :=
    (le_max_left _ _).trans (le_max_right _ _)
  have h₆ : ((M+g+1)/l+1) ≤ H₁ := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨m,L₀,L₁,l,Q,M+g,H₁,N,α,b₀,⟨h₀,h₁⟩,hl,hQ,add_pos hr.mp hg,h₂,hN,
    ⟨hr.ap,hα⟩,hr.bp,hsub,hsl,fun s => (hC s).trans h₄,h₃,?_⟩
  filter_upwards [hw] with T ht
  obtain ⟨ε,he,W,G,_,_,hW,hi,hj⟩ := ht.2.exists
  have h₇ := SignedRealization.Window.execute o band hY hc hcut hN hn hr hpr hα.le hl hsl
    h₂ h₅ h₆ ht.1 he.pos hW hi hj
  have h₈ := q.selected_rects e a band m hsub isCompact_Icc hY hr.ap ht.1.pos hg hl he.pos hW
  refine ⟨W,G,?_⟩
  filter_upwards [h₇,h₈] with h hh hrect
  obtain ⟨d⟩ := hh
  exact ⟨d.first,d.second,hrect,d.thin,⟨d.v,d.executes⟩,d.selects⟩

end SingleControl.TraceTransport
