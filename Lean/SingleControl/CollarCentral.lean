module

public import SingleControl.CollarMetric
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Central backward clearance and a word-independent physical displacement bound
-/

@[expose] public noncomputable section
namespace SingleControl.CollarWave
open Set Filter Topology
open LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Pulse.Cartesian
open scoped ContDiff

set_option maxHeartbeats 700000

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

def SmallProbes (dom : Domain Ω Γ) (B : Inlet.Band p t) (K : Set ℝ) (b : Coeff I)
    (κ T : ℝ) : Prop :=
  ∀ i, ∀ v ∈ K, ∀ z, PacketCut.Partial (vectors dom B i v b) z → T*‖z‖ ≤ κ/32

theorem SmallProbes.across (hp : SmallProbes dom B K b κ T)
    (hT : 0 < T) (hκ : κ < 1) (hv : v ∈ K) (hy : κ/8 < y.2) (i : Inlet.Fibre p t) :
    PacketCut.Across (vectors dom B i v b) y T (κ/32) (κ/32) (fun _ => True) := by
  refine ⟨?_,fun _ _ => trivial⟩
  intro z hz p he
  have hd := (PacketCut.shift_dist hT he).trans (add_le_add le_rfl (hp i _ hv z hz))
  exact ⟨by linarith [(abs_le.mp (PacketCut.coords hd).2).1,dist_nonneg (x:=p) (y:=y)],by linarith⟩

def Clear (dom : Domain Ω Γ) (p : Densities c) (A : List (Action w f Ω))
    (b : Coeff I) (h T M : ℝ) (x : Plane) :=
  ∃ y, Walk (-1) (Reversal.inlet c)ᶜ A.reverse x y ∧ dist y x ≤ M*h ∧
    traces dom p h (Reversal.inlet c)ᶜ (times T b) y

theorem Window.central (q : Window B U u) (e : Persistent dom B F U)
    (a : Aligned f c θ) (band : Band f Ω E δ R) (m : Cut.OutwardLift p Y)
    (hk : K ⊆ q.levels) (hc : IsCompact K) (hY : ProfileLift p Y)
    (hr : 0 < r) (hT : 0 < T) (hκ : κ ∈ Ioo (0:ℝ) 1) (hcut : κ < r*T*q.m)
    (hε : 0 < ε) (hM : 0 < M) (hm : q.MetricBound R M)
    (W : List (Leg q.levels)) (hw : InverseTest B K κ ε W)
    (b : Coeff I) (hp : SmallProbes dom B K b κ T) :
    ∃ σ > 0, ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ i, ∀ v ∈ K, ∀ d ∈ Ioc 0 σ,
      site B i v d ∈ Cut.initial m.flow (closure Ω) (r*T*h) →
      Clear dom p (W.map (q.run e a band h)) b h T (23*M) (site B i v d) := by
  have h₀ := q.sub.trans e.inside
  obtain ⟨σ,hσ,hs,hi⟩ := q.initial_depth (e := e) (a := a) (band := band)
    m hk hc hY hr hT hcut
  obtain ⟨_,_,h₁⟩ := q.realizes e a band hk hc W le_rfl (by linarith [hκ.1] : 0 < κ/8) hε
  obtain ⟨_,_,ρ,hρ,h₂⟩ := probe_test a band isOpen_Ioo h₀ hc hk dom b T
    (by linarith [hκ.1] : 0 < κ/32) (23*M)
  refine ⟨min σ ρ,lt_min hσ hρ,?_⟩
  filter_upwards [hi,h₁,h₂,eventually_small] with h hdep hw' hp' hh
  intro i v hv d hd hx
  have hd₀ : d ∈ Ioc 0 σ := ⟨hd.1,hd.2.trans (min_le_left _ _)⟩
  have hd' : d ∈ Ioc 0 (R/8) := ⟨hd.1,hd₀.2.trans hs⟩
  obtain ⟨y,hy,_,hpos⟩ := hw'.backward hw hk hv hd' (hdep i v hv d hd₀ hx)
  have hdist := hm.close hM hh.1 (hk hv) hd' hpos
  obtain ⟨v',hv',d',hd'',hsite,hproj,_⟩ := hpos
  have h₃ := hp' i v hv d ⟨hd.1,hd.2.trans (min_le_right _ _)⟩ y hdist _
    ⟨v',hv',d',hd'',hsite,rfl⟩ _ (by linarith [hκ.1] : 0 < κ/32) _
    (hp.across hT hκ.2 hv hproj i)
  exact ⟨y,hy.mono (away dom c),hdist,traces_mono h₃.1 (away dom c)⟩

end SingleControl.CollarWave
