module
public import SingleControl.SignedRealizationBand

/-! # Forward and inverse paths on signed branches -/

@[expose] public noncomputable section
namespace SingleControl.SignedRealization
open Set Filter Topology
open LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Pulse.Cartesian
open scoped ContDiff
open WavePacket WavePacket.Word SingleControl.Cone.Rough Planar.ArcControl SingleControl.CollarWave

variable {L R δ h d θ t s u : ℝ} {Ω Γ E : Set Plane} {f : Frame L} {U K : Set ℝ}
  {c : Arcs Ω Γ} {p : Densities c} {B : Inlet.Band p t} {I : Law p}

theorem signed_speed (I : Law p) (a : Aligned f c θ) (B : Inlet.Band p t)
    (ho : IsOpen U) (hs : U ⊆ Ioo B.low B.high) (i : Inlet.Fibre p t) (hu : u ∈ U) :
    (I.wall a B ho hs).q (Aligned.branch θ B i u) = u :=
  a.speed B ho hs i hu

theorem signed_location (I : Law p) (a : Aligned f c θ) (B : Inlet.Band p t)
    (ho : IsOpen U) (hs : U ⊆ Ioo B.low B.high) (i : Inlet.Fibre p t) (hu : u ∈ U)
    (h d : ℝ) :
    (I.wall a B ho hs).location h (Aligned.branch θ B i u) d = position B i h u d :=
  a.location B ho hs i hu h d

section
variable {i : Inlet.Fibre p t} {x : Plane} {S : Set Plane} {M : ℝ} {z : Scale L}

theorem exact_branch (a : Aligned f c θ) (b : Band f Ω E δ R) (ho : IsOpen U)
    (hs : U ⊆ Ioo B.low B.high) (hk : K ⊆ U) (P : Projection (I.wall a B ho hs) z f R)
    (he : Exact P Ω K h M) (hr : Retained (I.wall a B ho hs) f B K R h M)
    (hu : u ∈ K) (hd : d ∈ Ioc 0 (R/8)) (hx : x ∈ Ω ∩ shell f (R/4))
    (hm : dist x (site B i u d) ≤ M*h) :
    OnBranch B U i R h x S ↔ P.scaled h x ∈ S := by
  have h₀ := signed_speed I a B ho hs i (hk hu)
  have h₁ := he (Aligned.branch θ B i u) (h₀.symm ▸ hu) d hd x hx
  rw [a.site B i (hs (hk hu))] at h₁
  refine ⟨fun h' => ?_,fun h' => hr i u hu d hd x hm _ (h₁ hm _ h')⟩
  obtain ⟨s,_,e,he,hsite,hq⟩ := h₁ hm {P.scaled h x} rfl
  obtain ⟨v,hv,e',he',hx',hpos⟩ := h'
  have ht : |e| ≤ R := by rw [abs_of_pos he.1]; linarith [he.2,b.positive]
  have ht' : |e'| ≤ R := by rw [abs_of_pos he'.1]; linarith [he'.2,b.positive]
  have eq := hsite.trans (hx'.symm.trans (a.site B i (hs hv) e').symm)
  have hg : P.scaled h x = _ := (show _ = P.scaled h x from hq).symm.trans
    (b.unique_location _ h ht ht' eq)
  rw [hg,signed_location I a B ho hs i hv]
  exact hpos

end

section
variable {x₀ x y v : Plane} {w : Wall L U} {z : Scale L} {P : Projection w z f R}
  {K₀ C M κ : ℝ} {W : List (Leg U)} {A : Leg U → Action w f Ω}
  {S : Set Plane} {i : Inlet.Fibre p t}

/-- The frozen height u is not required to equal the incident level of
the current point x. The latter can already have undergone a cut or probe. -/
def Comparison (I : Law p) (B : Inlet.Band p t) (K : Set ℝ) (R h C M κ : ℝ)
    (W : List (Leg U)) (A : List (Action w f Ω)) :=
  ∀ i, ∀ u ∈ K, ∀ d ∈ Ioc 0 (R/8), ∀ x, dist x (site B i u d) ≤ C*h →
  ∀ y, OnBranch B U i R h x {y} →
  ∀ rev S, (∀ y ∈ S, κ ≤ y.2) → ∀ v, Route (weights I B i u,u) S (modelOrder rev W) y v →
  ∃ x', Walk (orientation rev) (tubeSet B U i Ω R h M (site B i u d) S)
    (physicalOrder rev A) x x' ∧ OnBranch B U i R h x' {z | dist z v ≤ M*h}

theorem compare_of_ready (a : Aligned f c θ) (b : Band f Ω E δ R) (ho : IsOpen U)
    (hs : U ⊆ Ioo B.low B.high) (hk : K ⊆ U) (P : Projection (I.wall a B ho hs) z f R)
    (hz : (I.wall a B ho hs).Matches z K)
    (hh : 0 < h) (hC : 0 ≤ C) (hK : 0 ≤ K₀) (hκ : 0 < κ)
    {A : Leg U → Action (I.wall a B ho hs) f Ω} (ha : Ready P h K₀ A W)
    (he : Exact P Ω K h (budget K₀ W.length C))
    (hr : Retained (I.wall a B ho hs) f B K R h (budget K₀ W.length C))
    (hm : ∀ x ∈ Ω, x ∈ inner f (R/8) → Room P Ω h x κ (budget K₀ W.length C)) :
    Comparison I B K R h C (budget K₀ W.length C) κ W (W.map A) := by
  intro i u hu d hd x hx y hy rev S hS v route
  have h₀ := signed_speed I a B ho hs i (hk hu)
  have hw := weight I a B ho hs i (hk hu)
  obtain ⟨h₁,h₂,h₃,_⟩ := incident P b hz (h₀.symm ▸ hu) hd h
  rw [a.site B i (hs (hk hu))] at h₁ h₂ h₃
  rw [Wall.frozen,hw,h₀] at h₃
  have h₄ {y : Plane} (T : Set Plane) := exact_branch (x := y) (S := T) a b ho hs hk P he hr (i := i) hu hd
  have h₅ : Close P h (site B i u d) C x y := by
    have hq : P.scaled h x = y := (h₄ {y} (hy.region a b hs)
      (hx.trans (mul_le_mul_of_nonneg_right (le_budget hK _ _) hh.le))).mp hy
    exact ⟨hx,by rw [hq,dist_self]; positivity⟩
  rw [← h₃] at route
  obtain ⟨x',hwalk,hclose⟩ := orientation_trace b hh hK hC hκ hS ha (hm _ h₁ h₂) rev route h₅
  refine ⟨x',hwalk.mono ?_,(h₄ _ hwalk.ends.2.1 hclose.physical).mpr hclose.scaled⟩
  rintro q ⟨h₆,p,hp,hq⟩
  exact ⟨h₆.1,hq.physical,(h₄ _ h₆ hq.physical).mpr ⟨p,hp,hq.scaled⟩⟩

end

section
variable {x₀ x y : Plane} {w : Wall L U} {A : List (Action w f Ω)}
  {C M κ ε : ℝ} {W : List (Leg U)} {S : Set Plane} {i : Inlet.Fibre p t}

theorem common_comparison (a : Aligned f c θ) (b : Band f Ω E δ R) (dom : Domain Ω Γ)
    (ho : IsOpen U) (hs : U ⊆ Ioo B.low B.high) (hc : IsCompact K) (hk : K ⊆ U)
    (W : List (Leg U)) (hC : 0 ≤ C) (hκ : 0 < κ) :
    ∃ M : ℝ, C ≤ M ∧ ∀ᶠ h : ℝ in 𝓝[>] 0,
      Comparison I B K R h C M κ W (W.map ((I.wall a B ho hs).program b dom h)) := by
  let w := I.wall a B ho hs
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

def Realizes (I : Law p) (B : Inlet.Band p t) (K : Set ℝ) (R h C M κ ε : ℝ)
    (W : List (Leg U)) (A : List (Action w f Ω)) :=
  ∀ i, ∀ u ∈ K, ∀ d ∈ Ioc 0 (R/8), ∀ x, dist x (site B i u d) ≤ C*h →
  ∀ y, OnBranch B U i R h x {y} →
  ∀ rev P, PacketCut.Robust (weights I B i u,u) (modelOrder rev W) y κ ε P →
    ∃ x', Walk (orientation rev) (safeSet B U i Ω R h M κ (site B i u d) y)
      (physicalOrder rev A) x x' ∧ OnBranch B U i R h x' {v | P v}

theorem Comparison.realizes (e : Comparison I B K R h C M κ W A)
    (hε : 0 < ε) (he : M*h ≤ ε) : Realizes I B K R h C M κ ε W A := by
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
      Realizes I B K R h C M κ ε W (W.map ((I.wall a B ho hs).program b dom h)) := by
  obtain ⟨M,hM,hm⟩ := common_comparison (I := I) a b dom ho hs hc hk W hC hκ
  have ht : Tendsto (fun h => M*h) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using (show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from nhdsWithin_le_nhds).const_mul M
  refine ⟨M,hM,?_⟩
  filter_upwards [hm,ht.eventually (gt_mem_nhds hε)] with h he hh
  exact he.realizes hε (le_of_lt hh)

end

section
variable {w : Wall L U} {C M N ε : ℝ} {W : List (Leg U)} {z : Scale L}

/-- Any orbit surviving in the closed domain and avoiding the inlet
satisfies the symmetric leg error model. There is no a priori lower
bound on its scaled distance from the wall. -/
def SurvivorTest (I : Law p) (B : Inlet.Band p t) (K : Set ℝ) (R h C M ε : ℝ)
    (W : List (Leg U)) (A : List (Action w f Ω)) :=
  ∀ i, ∀ u ∈ K, ∀ d ∈ Ioc 0 (R/8), ∀ x, dist x (site B i u d) ≤ C*h →
  ∀ y, OnBranch B U i R h x {y} →
  ∀ rev x', Walk (orientation rev) (closure Ω \ c.ξ '' Ioo 0 c.L)
      (physicalOrder rev A) x x' →
    Walk (orientation rev) {q | q ∈ Ω ∧ dist q (site B i u d) ≤ M*h ∧
      OnBranch B U i R h q univ} (physicalOrder rev A) x x' ∧
    OnBranch B U i R h x' {v | PacketCut.Jumps (weights I B i u,u) ε (modelOrder rev W) y v}

theorem survivor_of_ready (a : Aligned f c θ) (b : Band f Ω E δ R) (ho : IsOpen U)
    (hs : U ⊆ Ioo B.low B.high) (hk : K ⊆ U) (P : Projection (I.wall a B ho hs) z f R)
    (hz : (I.wall a B ho hs).Matches z K) (hh : 0 < h) (hN : 0 ≤ N)
    {A : Leg U → Action (I.wall a B ho hs) f Ω} (ha : Ready P h N A W)
    (hm : M = (W.length:ℝ)*N+C)
    (he : Exact P Ω K h M) (hr : Retained (I.wall a B ho hs) f B K R h M)
    (hj : ∀ l ∈ W, JumpReady P N M ε h Ω l)
    (hroom : ∀ x ∈ Ω, x ∈ inner f (R/8) → Room P Ω h x 1 M)
    (hi : ∀ i, ∀ u ∈ K, ∀ d ∈ Ioc 0 (R/8),
      ∀ x ∈ closure Ω \ c.ξ '' Ioo 0 c.L, dist x (site B i u d) ≤ M*h → x ∈ Ω) :
    SurvivorTest I B K R h C M ε W (W.map A) := by
  intro i u hu d hd x hx y hy rev x' hw
  have h₀ := signed_speed I a B ho hs i (hk hu)
  have h₁ := weight I a B ho hs i (hk hu)
  obtain ⟨hx₀,hx₁,hx₂,_⟩ := incident P b hz (h₀.symm ▸ hu) hd h
  rw [a.site B i (hs (hk hu))] at hx₀ hx₁ hx₂
  rw [Wall.frozen,h₀,h₁] at hx₂
  have h₂ := ha.short hh hN rev (fun _ h => h.1) hw hx
  rw [← hm] at h₂
  have h₃ := hroom _ hx₀ hx₁
  have h₄ {q : Plane} (S : Set Plane) (hq : q ∈ closure Ω \ c.ξ '' Ioo 0 c.L)
      (h₅ : dist q (site B i u d) ≤ M*h) :=
    exact_branch a b ho hs hk P he hr (i := i) (S := S) hu hd
      (x := q) ⟨hi i _ hu d hd q hq h₅,h₃.thick _ h₅⟩ h₅
  have h₅ : P.scaled h x = y := (h₄ {y} h₂.ends.1.1 h₂.ends.1.2).mp hy
  refine ⟨h₂.mono ?_,(h₄ _ h₂.ends.2.1 h₂.ends.2.2).mpr ?_⟩
  · rintro q ⟨hq,h₆⟩
    exact ⟨hi i _ hu d hd q hq h₆,h₆,(h₄ univ hq h₆).mpr (mem_univ _)⟩
  change PacketCut.Jumps (weights I B i u,u) ε _ y _
  rw [← hx₂,← h₅]
  apply surviving ha hx₀ hj rev
  apply h₂.mono
  rintro q ⟨hq,h₆⟩
  exact ⟨hq.1,h₃.thick q h₆,h₆⟩

theorem survivor_test (a : Aligned f c θ) (b : Band f Ω E δ R) (dom : Domain Ω Γ)
    (ho : IsOpen U) (hs : U ⊆ Ioo B.low B.high) (hc : IsCompact K) (hk : K ⊆ U)
    (W : List (Leg U)) (hC : 0 ≤ C) (hε : 0 < ε) :
    ∃ M : ℝ, C ≤ M ∧ ∀ᶠ h : ℝ in 𝓝[>] 0,
      SurvivorTest I B K R h C M ε W (W.map ((I.wall a B ho hs).program b dom h)) := by
  let w := I.wall a B ho hs
  obtain ⟨V,hv,hk',hs',hc'⟩ := exists_open_between_and_isCompact_closure hc ho hk
  obtain ⟨z,hz,hw⟩ := w.word_scale hc' hs' W
  obtain ⟨P⟩ := projection_exists b w z
  obtain ⟨N,hN,ha⟩ := w.ready P b dom hw
  let M := (W.length:ℝ)*N+C
  have hM : C ≤ M := le_add_of_nonneg_left (by positivity)
  have he := exact_eventually P b hc hv hk' (subset_closure.trans hs')
    (fun _ ht => hz _ (subset_closure ht)) M
  have hw' : w.Matches z K := fun s h => hz s (subset_closure (hk' h))
  refine ⟨M,hM,?_⟩
  filter_upwards [eventually_small,ha,he,retained_eventually a b ho hs hc hk M,
    eventually_jumps P b W hN (hC.trans hM) hε,room_eventually P b M zero_lt_one,
    eventually_interior a b ho hs hc hk M] with h hh hr hx h₁ h₂ h₃ h₄
  exact survivor_of_ready a b ho hs hk P hw' hh.1 hN hr rfl hx h₁ h₂ h₃ h₄

end

section
variable {dom : Domain Ω Γ} {F : Finset (Probe I)}
  {C M κ ε : ℝ}

namespace Window
variable (q : Window B U u) (e : Persistent dom B F U) (j : Inlet.Fibre p t)
  (a : Aligned f c θ) (b : Band f Ω E δ R)

def wall (e : Persistent dom B F U) (a : Aligned f c θ) : Wall L q.levels :=
  I.wall a B isOpen_Ioo (q.sub.trans e.inside)

def run (e : Persistent dom B F U) (a : Aligned f c θ) (b : Band f Ω E δ R)
    (h : ℝ) (l : Leg q.levels) : Action (q.wall e a) f Ω := (q.wall e a).program b dom h l

theorem realizes (hk : K ⊆ q.levels) (hc : IsCompact K) (W : List (Leg q.levels))
    (hC : 0 ≤ C) (hκ : 0 < κ) (hε : 0 < ε) :
    ∃ M : ℝ, C ≤ M ∧ ∀ᶠ h : ℝ in 𝓝[>] 0,
      Realizes I B K R h C M κ ε W (W.map (q.run e a b h)) :=
  realize_robust a b dom isOpen_Ioo (q.sub.trans e.inside) hc hk W hC hκ hε

theorem clear_patch (l : Leg q.levels) {r : ℝ} {x : Plane}
    (hx : ∀ i, ∀ v ∈ tsupport l.a.toFun, r ≤ dist x (c.ξ (B.a i v))) :
    ClearPatch (q.wall e a) f l r x := by
  intro s hs
  obtain ⟨i,_,he,_,_⟩ := a.cover B isOpen_Ioo (q.sub.trans e.inside) (l.a.inside hs)
  rw [he]
  exact hx _ _ hs

theorem off_patch (l : Leg q.levels) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ x ∈ closure Ω, ∀ r ∈ Ioc (0:ℝ) 1,
      (∀ i, ∀ v ∈ tsupport l.a.toFun, r ≤ dist x (c.ξ (B.a i v))) →
      ‖(q.run e a b h l).flow.Z x‖ ≤ M*h^2/r := by
  obtain ⟨M,hM,hm⟩ := (q.wall e a).off_patch_closure b dom l
  refine ⟨M,hM,?_⟩
  filter_upwards [hm] with h he
  exact fun _ hx _ hr hv => he _ hx _ hr (q.clear_patch e a l hv)

theorem on_site [Live I B j U] (i : Inlet.Fibre p t) {v : ℝ} (hv : v ∈ q.levels) :
    f.chart (Aligned.branch θ B i v) d = site B i v d ∧
    (q.wall e a).frozen (Aligned.branch θ B i v) = ((q.data e j).w i v,v) ∧
    (q.wall e a).location h (Aligned.branch θ B i v) d = position B i h v d := by
  have hs := q.sub.trans e.inside
  exact ⟨a.site B i (hs hv) d,Prod.ext (weight I a B isOpen_Ioo hs i hv)
    (signed_speed I a B isOpen_Ioo hs i hv),signed_location I a B isOpen_Ioo hs i hv _ _⟩

end Window

end

end SingleControl.SignedRealization
