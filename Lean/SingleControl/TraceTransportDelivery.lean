module
public import SingleControl.TraceTransportChain

/-! # Short realizations with the exact mask and forward transport -/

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


open TransportBridge (Short)
open Reversal (inlet)
variable {ℓ ℓ' : ℝ} {P : List (Probe I × ℝ)}

theorem prepared {A : List (Action (q.wall e a) f Ω)}
    (band : CollarWave.Band f Ω E δ R) (hY : ProfileLift p Y)
    (m : Cut.OutwardLift p Y) (hℓ : 0 < ℓ)
    (hs : ∀ x ∈ Cut.initial m.flow (closure Ω) ℓ, ∃ y, Walk (-1) (inlet c)ᶜ A.reverse x y)
    (he : SignedRealization.eligible P)
    (hp : SignedRealization.path_clear dom p
      (Signed.waves A.reverse '' Cut.initial m.flow (closure Ω) ℓ) P) :
    ∃ v : Cut.Passage Ω, Signed.Transports v (transport dom m ℓ A P) (survivors dom m ℓ A P) ∧
      Short dom c Y I.φ (v.operator dom.isOpen) ℓ := by
  have hc := Cut.compact m.flow dom.bounded hℓ.le
  obtain ⟨hw,hw'⟩ := SignedRealization.collar_move (dom := dom) (A := A.reverse)
    (a₀ := a) (B := B) (ho := isOpen_Ioo) (hi := q.sub.trans e.inside)
    hY band hc (Cut.initial_sub m.flow hℓ.le) hs
  have h := walk_after hY hw hc hw' he hp
  let l := Cut.last m.flow dom.isOpen ℓ hℓ.le
  have hm : MapsTo l.back l.active (Cut.initial m.flow (closure Ω) ℓ) :=
    fun _ hx => (Cut.accepted m.flow hℓ.le hx).1
  have hv : (h.passage l hm).active = Cut.finalSet m.flow Ω ℓ := rfl
  have heq : (h.passage l hm).back =
      (walk dom p P ∘ Signed.waves A.reverse) ∘ m.flow.Φ (-ℓ) := rfl
  refine ⟨h.passage l hm,⟨(m.flow.spatial ℓ).continuous.comp
    ((Signed.forward_waves_continuous A).comp (advance_continuous dom p P)),?_,?_,?_,?_⟩,?_⟩
  · intro x
    rw [heq,SignedRealization.transport,before_cut]
    simp only [Function.comp_apply,← m.flow.add,neg_add_cancel,m.flow.identity,
      Signed.waves_left,SignedRealization.walk_advance]
  · intro x
    rw [heq,SignedRealization.transport,before_cut]
    simp only [Function.comp_apply,advance_walk,Signed.waves_right,← m.flow.add,
      add_neg_cancel,m.flow.identity]
  · intro x
    rw [hv]
    exact initial_iff m ℓ _
  · rw [hv]
    exact Cut.terminal_sub m.flow hℓ.le
  exact ClearanceBridge.extend (h.links l (h.passage l hm) hm rfl (fun _ _ => rfl))
    (ClearanceBridge.outflow I hY (ClearanceBridge.realization dom hY m) hℓ)

theorem prepared_one {A : List (Action (q.wall e a) f Ω)}
    (band : CollarWave.Band f Ω E δ R) (hY : ProfileLift p Y)
    (m : Cut.OutwardLift p Y) (hℓ : 0 < ℓ)
    (hc : ∀ x ∈ Cut.initial m.flow (closure Ω) ℓ,
      SignedRealization.Clear dom p A ([] : Coeff I) h T M x) :
    ∃ v : Cut.Passage Ω, Signed.Transports v (m.flow.Φ ℓ ∘ Signed.forward_waves A)
      (Signed.forward_waves A ⁻¹' Cut.initial m.flow Ω ℓ) ∧
      Short dom c Y I.φ (v.operator dom.isOpen) ℓ :=
  prepared (q := q) (e := e) (a := a) (A := A) (P := ([] : List (Probe I × ℝ)))
    band hY m hℓ (fun _ hx => (hc _ hx).wave) (by simp [eligible]) (by simp [path_clear])

theorem prepared_two {A A' : List (Action (q.wall e a) f Ω)}
    (band : CollarWave.Band f Ω E δ R) (hY : ProfileLift p Y)
    (m : Cut.OutwardLift p Y) (hα : 0 < α) (hT : 0 < T) (hh : 0 < h)
    (hb : ∀ k, 0 < b₀ k)
    (hc : ∀ x ∈ Cut.initial m.flow (closure Ω) (α*T*h),
      SignedRealization.Clear dom p A ([] : Coeff I) h T M x)
    (hc' : ∀ x ∈ Cut.initial m.flow (closure Ω) (T*h),
      SignedRealization.Clear dom p A' (SignedRealization.retreat b₀) h T M x) :
    ∃ v : Cut.Passage Ω, Signed.Transports v
      (SignedRealization.delivery dom m A A' α b₀ T h)
      (SignedRealization.twoSurvivors dom m A A' α b₀ T h) ∧
      Short dom c Y I.φ (v.operator dom.isOpen) ((α+1)*T*h) := by
  obtain ⟨u,hu,hk⟩ := prepared_one band hY m (mul_pos (mul_pos hα hT) hh) hc
  obtain ⟨v,hv,hl⟩ := prepared (q := q) (e := e) (a := a) (A := A')
    band hY m (mul_pos hT hh) (fun _ hx => (hc' _ hx).wave)
    (SignedRealization.schedule_eligible hb (mul_pos hT hh).le)
    (SignedRealization.clear_schedule hb hh hT hc')
  refine ⟨Signed.chain u v,hu.comp hv,?_⟩
  rw [Signed.chain_operator,show (α+1)*T*h = α*T*h + T*h by ring]
  exact successive hk hl

end SingleControl.TraceTransport
