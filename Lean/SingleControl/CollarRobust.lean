module

public import SingleControl.CollarBranchRoute
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Uniform comparison and realization of robust model tests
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

variable {x₀ x y : Plane} {w : Wall L U} {A : List (Action w f Ω)}
  {C M κ ε : ℝ} {W : List (Leg U)} {S : Set Plane} {i : Inlet.Fibre p t}

theorem common_comparison (a : Aligned f c θ) (b : Band f Ω E δ R) (dom : Domain Ω Γ)
    (ho : IsOpen U) (hs : U ⊆ Ioo B.low B.high) (hc : IsCompact K) (hk : K ⊆ U)
    (W : List (Leg U)) (hC : 0 ≤ C) (hκ : 0 < κ) :
    ∃ M : ℝ, C ≤ M ∧ ∀ᶠ h : ℝ in 𝓝[>] 0,
      Comparison B K R h C M κ W (W.map ((a.standard B ho hs).program b dom h)) := by
  let w := a.standard B ho hs
  obtain ⟨V,hv,hk',hs',hc'⟩ := exists_open_between_and_isCompact_closure hc ho hk
  obtain ⟨z,hz,hw⟩ := w.word_scale hc' hs' W
  obtain ⟨P⟩ := projection_exists b w z
  obtain ⟨N,hN,ha⟩ := w.ready P b dom hw
  let M := budget N W.length C
  have he := exact_eventually P b hc hv hk' (subset_closure.trans hs')
    (fun _ ht => hz _ (subset_closure ht)) M
  have hw' : w.Matches z K := fun s h => hz s (subset_closure (hk' h))
  refine ⟨M,le_budget hN _ _,?_⟩
  filter_upwards [eventually_small,ha,he,retained_eventually a b ho hs hc hk M,
    room_eventually P b M hκ] with h hh hr hx h₁ h₂
  exact compare_of_ready a b ho hs hk P hw' hh.1 hC hN hκ hr hx h₁ h₂

theorem OnBranch.mono {T : Set Plane} (e : OnBranch B U i R h x S) (hsub : S ⊆ T) :
    OnBranch B U i R h x T := by
  obtain ⟨u,hu,d,hd,hx,he⟩ := e
  exact ⟨u,hu,d,hd,hx,hsub he⟩

def safeSet (B : Inlet.Band p t) (U : Set ℝ) (i : Inlet.Fibre p t)
    (Ω : Set Plane) (R h M κ : ℝ) (x₀ y : Plane) : Set Plane :=
  {q | q ∈ Ω ∧ dist q x₀ ≤ M*h ∧ OnBranch B U i R h q {z | κ < z.2 ∧ dist z y ≤ 23}}

/-- A robust cut test gives actual paths and its endpoint predicate on
the actual new coordinates. This also accepts a shifted starting point
on the same branch and uses the original frozen height. -/
def Realizes (B : Inlet.Band p t) (K : Set ℝ) (R h C M κ ε : ℝ)
    (W : List (Leg U)) (A : List (Action w f Ω)) :=
  ∀ i, ∀ u ∈ K, ∀ d ∈ Ioc 0 (R/8), ∀ x, dist x (site B i u d) ≤ C*h →
  ∀ y, OnBranch B U i R h x {y} →
  ∀ rev P, PacketCut.Robust (B.W i u,u) (modelOrder rev W) y κ ε P →
    ∃ x', Walk (orientation rev) (safeSet B U i Ω R h M κ (site B i u d) y)
      (physicalOrder rev A) x x' ∧ OnBranch B U i R h x' {v | P v}

theorem Comparison.realizes (e : Comparison B K R h C M κ W A)
    (hε : 0 < ε) (he : M*h ≤ ε) : Realizes B K R h C M κ ε W A := by
  intro i u hu d hd x hx y hy rev P robust
  obtain ⟨v,hr,hp⟩ := robust
  have hs : ∀ q ∈ PacketCut.Safe y κ ε 23, κ ≤ q.2 :=
    fun _ hq => (hq _ (by simpa using hε.le)).1.le
  obtain ⟨x',h₁,h₂⟩ := e i u hu d hd x hx y hy rev _ hs v hr
  refine ⟨x',h₁.mono ?_,h₂.mono (fun _ h' => hp _ (le_trans h' he))⟩
  rintro q ⟨hq,hq',h₃⟩
  refine ⟨hq,hq',h₃.mono ?_⟩
  rintro z ⟨v,hv,hz⟩
  exact hv z (hz.trans he)

theorem realize_robust (a : Aligned f c θ) (b : Band f Ω E δ R) (dom : Domain Ω Γ)
    (ho : IsOpen U) (hs : U ⊆ Ioo B.low B.high) (hc : IsCompact K) (hk : K ⊆ U)
    (W : List (Leg U)) (hC : 0 ≤ C) (hκ : 0 < κ) (hε : 0 < ε) :
    ∃ M : ℝ, C ≤ M ∧ ∀ᶠ h : ℝ in 𝓝[>] 0,
      Realizes B K R h C M κ ε W (W.map ((a.standard B ho hs).program b dom h)) := by
  obtain ⟨M,hM,hm⟩ := common_comparison a b dom ho hs hc hk W hC hκ
  have ht : Tendsto (fun h => M*h) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using (show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from nhdsWithin_le_nhds).const_mul M
  refine ⟨M,hM,?_⟩
  filter_upwards [hm,ht.eventually (gt_mem_nhds hε)] with h he hh
  exact he.realizes hε (le_of_lt hh)

end SingleControl.CollarWave
