module

public import SingleControl.CollarAssemble
public import SingleControl.CollarFluxSigns
public import SingleControl.SignedCleared
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Order of the physical choices and the common data for every wavelength
-/

@[expose] public noncomputable section
namespace SingleControl.CollarWave
open Set Filter Topology
open LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Pulse.Cartesian
open scoped ContDiff

set_option maxHeartbeats 1100000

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

/-- The common bound H₁, probe clocks b₀, and first cut factor α
are fixed before T. The lists depend on T but not on h. -/
structure Family (m : Cut.OutwardLift p Y) (q : Window B U u) (e : Persistent dom B F U)
    (a : Aligned f c θ) (band : Band f Ω E δ R) (j : Inlet.Fibre p t)
    (K : Set ℝ) (τ l Q α : ℝ) (b₀ : ↥F → ℝ) (H₁ N : ℝ) : Prop where
  sub : K ⊆ q.levels
  compact : IsCompact K
  ap : α ∈ Ioc (0:ℝ) 1
  bp : ∀ k, 0 < b₀ k
  short : travel dom p (retreat b₀) ≤ 1
  slopes : ∀ i, ∀ v ∈ K, |deriv p.u (B.a i v)| ∈ Icc l Q
  floor : 0 < l
  ceiling : 0 < Q
  one : 1 ≤ H₁
  reciprocal : 1 / l ≤ H₁
  curvature : ∀ s, |f.k s| ≤ H₁
  metric : 0 < N
  all : ∀ᶠ T : ℝ in 𝓝[>] 0, ∃ W G : List (Leg q.levels),
    ∀ᶠ h : ℝ in 𝓝[>] 0, Nonempty (Applied dom p Y f θ B K (q.data e j).C m
      (W.map (q.run e a band h)) (G.map (q.run e a band h)) α b₀ τ T h H₁ N)

theorem Family.physical (p₀ : Family m q e a band j K τ l Q α b₀ H₁ N) :
    ∀ᶠ T : ℝ in 𝓝[>] 0, ∀ᶠ h : ℝ in 𝓝[>] 0,
      Nonempty (Physical dom p Y f θ B K (q.data e j).C τ T h H₁ ((α+1)*T*h)) := by
  filter_upwards [p₀.all] with T ht
  obtain ⟨W,G,hg⟩ := ht
  filter_upwards [hg] with h hh
  obtain ⟨d⟩ := hh
  exact ⟨_,_,d.v,d.executes,d.thin,d.selects⟩

theorem Window.uniform (o : Signed.OutsideData m q e a r₀)
    (band : Band f Ω E δ R) (hY : ProfileLift p Y) (hc : Cut.Clears m)
    (hcut : Cut.realizes m dom) (hp : ∀ k ∈ F, Probe.permitted p (Signed.traces dom p Y) k)
    (hr : (q.data e j).Ready K α b₀ g r M ξ) (hpr : Affordable dom B q.levels b₀ g r₀)
    (hα : α ≤ 1) (hl : 0 < l) (hQ : 0 < Q)
    (hb : ∀ i, ∀ v ∈ K, |deriv p.u (B.a i v)| ∈ Icc l Q)
    (words : ∀ᶠ T : ℝ in 𝓝[>] 0, PacketCut.Scale τ l Q α q.m g r M T ∧
      ∃ ε > 0, ∃ W G : List (Leg q.levels), (q.data e j).Two K α b₀ τ l Q g M T ε W G ∧
        InverseTest B q.levels (l*T^7/4) ε W ∧ InverseTest B q.levels (T*g/4) ε G) :
    ∃ H₁ N, Family m q e a band j K τ l Q α b₀ H₁ N := by
  obtain ⟨N,hN,hn⟩ := q.metric (e := e) (a := a) R band.positive
  obtain ⟨C,_,hC⟩ := Pulse.Cylinder.periodic_bound f.length f.ck f.periodK
  let D := max (max 1 (1/l)) C
  let H₁ := max D (max (moveBound m (1+23*N)) ((M+g+1)/l+1))
  have h₁ : 1 ≤ H₁ := ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)
  have h₂ : 1/l ≤ H₁ := ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)
  have h₃ : C ≤ H₁ := (le_max_right _ _).trans (le_max_left _ _)
  have h₄ : moveBound m (1+23*N) ≤ H₁ := (le_max_left _ _).trans (le_max_right _ _)
  have h₅ : ((M+g+1)/l+1) ≤ H₁ := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨H₁,N,hr.lev.inside,hr.lev.compact,⟨hr.ap,hα⟩,hr.bp,hpr.1,hb,hl,hQ,h₁,h₂,
    fun s => (hC s).trans h₃,hN,?_⟩
  filter_upwards [words] with T ht
  obtain ⟨hs,ε,he,W,G,hmodel,hi,hg⟩ := ht
  exact ⟨W,G,Window.execute o band hY hc hcut hp hN hn hr hpr hα hl hb h₁ h₄ h₅ hs he
    hmodel hi hg⟩

end SingleControl.CollarWave
