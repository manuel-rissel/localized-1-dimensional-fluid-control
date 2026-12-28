module
public import SingleControl.TraceTransportDelivery

/-! # Actual terminal errors for both packet masks at every positive viscosity -/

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


open TransportBridge Reset MeasureTheory

/-- Comparison with the ideal map on the exact surviving set.
Preparation, forcing and the pre-existing coefficient are arbitrary
compact families with a common free tail. -/
def TerminalMask (dom : Domain Ω Γ) (p : Densities c) (I : Law p) (S : Set Plane)
    (G : Plane → Plane) (d : ℝ) : Prop :=
  ∀ {A : Type} [TopologicalSpace A] [CompactSpace A] [T2Space A]
    {ν b t η ε : ℝ} {D : A → ℝ → ℝ},
    0 < ν → 0 ≤ b → b < t → 0 < η → 0 < ε →
    ∀ (X : C(A,Solenoidal Ω)) (F : C(A,Drive Ω t)), Prior t b D →
    ∃ β, ContDiff ℝ ∞ β ∧ HasCompactSupport β ∧ tsupport β ⊆ Ioo b t ∧
      (∫ r in b..t, β r) = -d ∧
      (∀ r ∈ Icc b t, (∫ s in b..r, β s) ∈ Icc (-d-η) η) ∧
      ∃ V Z W : C(A,Scalar Ω),
        Response dom p I.φ ν t X F D V ∧
        Response dom p I.φ ν t X F (fun k => D k + β) Z ∧
        ∀ k, (∀ᵐ x ∂volume.restrict S, W k (G x) = V k x) ∧
          (∀ᵐ x ∂volume.restrict Ω, x ∉ G '' S → W k x = 0) ∧ ‖Z k - W k‖ < ε

theorem terminal {S : Set Plane} {G : Plane → Plane} (hY : ProfileLift p Y)
    (h : ∃ v : Cut.Passage Ω, Signed.Transports v G S ∧
      Short dom c Y I.φ (v.operator dom.isOpen) d) :
    TerminalMask dom p I S G d := by
  intro A _ _ _ ν b t η ε D hν hb ht hη hε X F hD
  obtain ⟨v,hv,h⟩ := h
  obtain ⟨β,hβ,V,Z,hV,hZ,hc⟩ := Short.viscosity h hY I.trace I.nonzero hν hb ht hη hε X F hD
  let W : C(A,Scalar Ω) := ⟨fun k => v.operator dom.isOpen (V k),
    (v.operator dom.isOpen).continuous.comp V.continuous⟩
  refine ⟨β,hβ.piece.smooth,hβ.piece.compact,hβ.piece.support,(ClearanceBridge.totals hβ hb).1,
    (ClearanceBridge.totals hβ hb).2,V,Z,W,hV,hZ,?_⟩
  intro k
  rw [hv.image]
  have hh := transported hv dom.isOpen (V k)
  exact ⟨hh.transported,hh.discarded,hc k⟩

theorem implement_one {A : List (Action (q.wall e a) f Ω)}
    (band : CollarWave.Band f Ω E δ R) (hY : ProfileLift p Y)
    (m : Cut.OutwardLift p Y) (hT : 0 < T) (hh : 0 < h)
    (hc : ∀ x ∈ Cut.initial m.flow (closure Ω) (T*h),
      SignedRealization.Clear dom p A ([] : Coeff I) h T M x) :
    TerminalMask dom p I (Signed.forward_waves A ⁻¹' Cut.initial m.flow Ω (T*h))
      (m.flow.Φ (T*h) ∘ Signed.forward_waves A) (T*h) :=
  terminal hY (prepared_one band hY m (mul_pos hT hh) hc)

theorem implement_two {A A' : List (Action (q.wall e a) f Ω)}
    (band : CollarWave.Band f Ω E δ R) (hY : ProfileLift p Y)
    (m : Cut.OutwardLift p Y) (hα : 0 < α) (hT : 0 < T) (hh : 0 < h)
    (hb : ∀ k, 0 < b₀ k)
    (hc : ∀ x ∈ Cut.initial m.flow (closure Ω) (α*T*h),
      SignedRealization.Clear dom p A ([] : Coeff I) h T M x)
    (hc' : ∀ x ∈ Cut.initial m.flow (closure Ω) (T*h),
      SignedRealization.Clear dom p A' (SignedRealization.retreat b₀) h T M x) :
    TerminalMask dom p I (SignedRealization.twoSurvivors dom m A A' α b₀ T h)
      (SignedRealization.delivery dom m A A' α b₀ T h) ((α+1)*T*h) :=
  terminal hY (prepared_two band hY m hα hT hh hb hc hc')

end SingleControl.TraceTransport
