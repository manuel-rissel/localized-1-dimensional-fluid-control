module

public import SingleControl.CollarClearBoth
public import SingleControl.SignedThin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# A common physical two-cut word for all calibrated incident packets
-/

@[expose] public noncomputable section
namespace SingleControl.CollarWave
open Set Filter Topology
open LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Pulse.Cartesian
open scoped ContDiff

set_option maxHeartbeats 1300000

open WavePacket WavePacket.Word SingleControl.Cone.Rough Planar.ArcControl

variable {L R δ h d θ t s u : ℝ} {Ω Γ E : Set Plane} {f : Frame L} {U K : Set ℝ}
  {c : Arcs Ω Γ} {p : Densities c} {B : Inlet.Band p t}

variable {X : Plane → Plane} {A C M N ε r : ℝ} {x₀ x y : Plane} {w : Wall L U}
  {z : Scale L} {dom : Domain Ω Γ} {I : Set ℝ} {F : Finset (Separate.Probe I)}
  {Y : H Ω} {i : Inlet.Fibre p t}

open SingleControl.Separate

variable {D G : Set Plane} {b : Coeff I} {T : ℝ}

variable {q : Window B U u} {e : Persistent dom B F U} {j : Inlet.Fibre p t}
  {m : Cut.OutwardLift p Y} {κ σ v : ℝ} {a : Aligned f c θ} {band : Band f Ω E δ R}
  {W G' : List (Leg q.levels)}

variable {H₀ : Set ℝ} {V₀ : ℝ}

variable {l g Q α β μ τ ν σ₁ σ₂ σ₃ M₁ M₂ M₃ M₄ M₅ : ℝ}
  {b₀ : ↥F → ℝ} {A₁ A₂ : List (Action w f Ω)} {J : Plane → Prop}

variable {r₀ : ℝ} {o : Signed.OutsideData m q e a r₀}

variable {ξ H₁ : ℝ}

/-- Every family of packets on the same chosen phase windows uses the
same passage, including the same exceptional set and the same kick. -/
structure Physical (dom : Domain Ω Γ) (p : Densities c) (Y : H Ω) (f : Frame L) (θ : ℝ)
    (B : Inlet.Band p t) (K : Set ℝ) (C₀ : Inlet.Fibre p t → Prop)
    (τ T h M duration : ℝ) where
  S : Set Plane
  G : Plane → Plane
  v : Cut.Passage Ω
  executes : Execution dom p Y S G v h M duration
  thin : Motion.Thin Ω S (M*h)
  selects : ∀ {ι : Type} {g : ι → ℝ → ℝ} {μ : ℝ → ℝ},
    Labels f θ B K C₀ τ T h g μ → (∀ s, |μ s| ≤ M) → (∀ s, |f.k s| ≤ M) →
    Calibration.Selection f (closure Ω) S G T h (T^6*h) M g μ

theorem Window.physical (o : Signed.OutsideData m q e a r₀)
    (band : Band f Ω E δ R) (hY : ProfileLift p Y) (hc : Cut.Clears m)
    (hcut : Cut.realizes m dom) (hp : ∀ k ∈ F, Probe.permitted p (Signed.traces dom p Y) k)
    (hN : 0 < N) (hn : q.MetricBound R N)
    (hr : (q.data e j).Ready K α b₀ g r M ξ) (hpr : Affordable dom B q.levels b₀ g r₀)
    (hα : α ≤ 1) (hl : 0 < l)
    (hbounds : ∀ i, ∀ v ∈ K, |deriv p.u (B.a i v)| ∈ Icc l Q)
    (hH : 1 ≤ H₁) (hm : moveBound m (1+23*N) ≤ H₁)
    (hm' : ((M+g+1)/l+1) ≤ H₁)
    (hs : PacketCut.Scale τ l Q α q.m g r M T) (he : 0 < ε)
    (hmodel : (q.data e j).Two K α b₀ τ l Q g M T ε W G')
    (hw : InverseTest B q.levels (l*T^7/4) ε W)
    (hv : InverseTest B q.levels (T*g/4) ε G') :
    ∀ᶠ h : ℝ in 𝓝[>] 0,
      Nonempty (Physical dom p Y f θ B K (q.data e j).C τ T h H₁ ((α+1)*T*h)) := by
  have hT : T ∈ Ioo (0:ℝ) 1 := ⟨hs.pos,hs.small⟩
  have h₀ := Window.two_clear o band hY hc hN hn hr hpr hs hl he hw hv
  have h₁ := q.selected_rects e a band m hr.lev.inside hr.lev.compact hY hr.ap hs.pos
    hr.dp hl he hmodel
  have h₂ := q.selection e a band hr.lev.inside hr.lev.compact hT hl
    (add_nonneg hr.mp.le hr.dp.le) hm' hbounds τ
  filter_upwards [eventually_small,h₀,h₁,h₂] with h hh hclear hrect hsel
  obtain ⟨h₃,h₄⟩ := hclear
  obtain ⟨v,hv⟩ := execute (q := q) (e := e) (a := a) band hY hh.1 hcut
    ⟨hr.ap,hα⟩ hT hp hr.bp hpr.1 h₃ h₄ hH hm
  have ht := Signed.survivor_thin hh.1 ⟨hr.ap,hα⟩ hT hpr.1 h₃ h₄ (by positivity) hm
  exact ⟨_,_,v,hv,ht,hsel hv.moves hrect⟩

end SingleControl.CollarWave
