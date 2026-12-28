module
public import SingleControl.SignedRealizationExecution

/-! # Signed active and passive data on one collar grid -/

@[expose] public noncomputable section
namespace SingleControl.SignedRealization

section
open SingleControl.CollarWave SingleControl.Signed
open Set Filter Metric LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Reversal SingleControl.JointWall SingleControl.Cone.Rough
open Planar.ArcControl SingleControl.CollarWave SingleControl.Pulse.Cartesian
open WavePacket WavePacket.Word
open scoped Topology ContDiff InnerProductSpace

variable {Ω Γ E N : Set Plane} {c : Arcs Ω Γ} {p : Densities c}
  {dom : Domain Ω Γ} {Y : H Ω} {m : Cut.OutwardLift p Y}
  {r t ε δ h u d θ L R T A : ℝ} {f : Frame L} {U K H₀ : Set ℝ} {I : Law p}
  {B : Inlet.Band p t} {q : Window B U u} {F : Finset (Probe I)}
  {e : Persistent dom B F U} {a : Aligned f c θ} {b : CollarWave.Band f Ω E δ R}
  {W : List (Leg q.levels)} {x y : Plane}

variable {M N α : ℝ} {w : Wall L U} {A₁ A₂ : List (Action w f Ω)}
    {P : Coeff I} {b₀ : ↥F → ℝ}

theorem waves_deep (hh : 0 < h) (hM : 0 ≤ M) (hr : r ∈ Ioc (0:ℝ) 1)
    (hc : ∀ y ∈ Cut.initial m.flow (closure Ω) (r*h), Clear dom p A₁ P h T M y)
    (hb : closedBall x ((m.A+M)*h) ⊆ Ω) :
    forward_waves A₁ x ∈ Cut.initial m.flow Ω (r*h) := by
  have ha : 0 ≤ m.A := (norm_nonneg _).trans (m.flow.bounded x)
  have ht := mul_pos hr.1 hh
  have hd : closedBall x (M*h) ⊆ Cut.initial m.flow Ω (r*h) := by
    intro y hy u hu
    have hu' : u / (r*h) ∈ Icc (0:ℝ) 1 := ⟨div_nonneg hu.1 ht.le,(div_le_one ht).mpr hu.2⟩
    have he := short_dist m.flow r hh y hu'
    rw [shortPath,mul_div_cancel₀ _ ht.ne',abs_of_pos hr.1] at he
    apply hb
    rw [mem_closedBall,add_mul]
    exact (dist_triangle _ y _).trans (add_le_add (he.trans
      (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left ha hr.2) hh.le)) (mem_closedBall.mp hy))
  apply hd
  exact waves_ball (mul_nonneg hM hh.le) (fun y hy =>
    (hc _ (show y ∈ Cut.initial m.flow (closure Ω) (r*h) from
      fun u hu => subset_closure (hd hy u hu))).back.1)

end

section
open SingleControl.CollarWave SingleControl.Signed
open Set Filter Metric LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Reversal SingleControl.JointWall SingleControl.Cone.Rough
open Planar.ArcControl SingleControl.CollarWave SingleControl.Pulse.Cartesian
open WavePacket WavePacket.Word
open scoped Topology ContDiff InnerProductSpace

variable {Ω Γ E N : Set Plane} {c : Arcs Ω Γ} {p : Densities c}
  {dom : Domain Ω Γ} {Y : H Ω} {m : Cut.OutwardLift p Y}
  {r t ε δ h u d θ L R T A : ℝ} {f : Frame L} {U K H₀ : Set ℝ} {I : Law p}
  {B : Inlet.Band p t} {q : Window B U u} {F : Finset (Probe I)}
  {e : Persistent dom B F U} {a : Aligned f c θ} {b : CollarWave.Band f Ω E δ R}
  {W : List (Leg q.levels)} {x y : Plane}

variable {M N α : ℝ} {w : Wall L U} {A₁ A₂ : List (Action w f Ω)}
    {P : Coeff I} {b₀ : ↥F → ℝ}

theorem survivor_thin (hh : 0 < h) (hα : α ∈ Ioc (0:ℝ) 1) (hT : T ∈ Ioo (0:ℝ) 1)
    (ht : travel dom p (retreat b₀) ≤ 1)
    (hc : ∀ y ∈ Cut.initial m.flow (closure Ω) (α*T*h),
      Clear dom p A₁ ([] : Coeff I) h T M y)
    (hc' : ∀ y ∈ Cut.initial m.flow (closure Ω) (T*h),
      Clear dom p A₂ (retreat b₀) h T M y)
    (hM : 0 ≤ M) (hm : moveBound m M ≤ N) :
    Motion.Thin Ω (twoSurvivors dom m A₁ A₂ α b₀ T h) (N*h) := by
  intro x hx
  by_contra! hn
  have hb := ball_inside hx.1 hn
  have h₀ : 0 ≤ m.A := (norm_nonneg _).trans (m.flow.bounded x)
  have h₁ : closedBall x ((m.A+M)*h) ⊆ Ω := by
    apply Subset.trans _ hb
    exact closedBall_subset_closedBall (mul_le_mul_of_nonneg_right
      ((show m.A+M ≤ moveBound m M by unfold moveBound; linarith).trans hm) hh.le)
  have hy := waves_deep hh hM ⟨mul_pos hα.1 hT.1,
    (mul_le_of_le_one_right hα.1.le hT.2.le).trans hα.2⟩ hc h₁
  let y := m.flow.Φ (α*T*h) (forward_waves A₁ x)
  let z := advance dom p (schedule F b₀ (T*h)) y
  have hy' : dist y x ≤ (m.A+M)*h := wave_distance hα hT hh hc hy
  have hz : dist z y ≤ h := probe_distance dom p b₀ hT hh ht y
  have h₂ : closedBall z ((m.A+M)*h) ⊆ Ω := by
    intro u hu
    apply hb
    rw [mem_closedBall]
    refine (dist_triangle4 _ z y _).trans
      ((add_le_add (add_le_add (mem_closedBall.mp hu) hz) hy').trans ?_)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hm hh.le)
    unfold moveBound
    exact le_of_eq (by ring)
  exact hx.2 ⟨hy,waves_deep hh hM ⟨hT.1,hT.2.le⟩ hc' h₂⟩

end

section
open SingleControl.CollarWave SingleControl.Signed
open Set Filter Topology
open LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Pulse.Cartesian
open scoped ContDiff

open WavePacket WavePacket.Word SingleControl.Cone.Rough Planar.ArcControl

variable {L R δ h d θ t s u : ℝ} {Ω Γ E : Set Plane} {f : Frame L} {U K : Set ℝ}
  {c : Arcs Ω Γ} {p : Densities c} {B : Inlet.Band p t}

variable {X : Plane → Plane} {A C M N ε r : ℝ} {x₀ x y : Plane} {w : Wall L U}
  {z : Scale L} {dom : Domain Ω Γ} {I : Law p} {F : Finset (Probe I)}
  {Y : H Ω} {i : Inlet.Fibre p t}

open SingleControl.Separate

variable {D G : Set Plane} {b : Coeff I} {T : ℝ}

variable {q : Window B U u} {e : Persistent dom B F U} {j : Inlet.Fibre p t}
  {m : Cut.OutwardLift p Y} {κ σ v : ℝ} {a : Aligned f c θ} {band : Band f Ω E δ R}
  {W G' : List (Leg q.levels)}

variable {H₀ : Set ℝ} {V₀ : ℝ}

variable {l g Q α β μ τ ν σ₁ σ₂ σ₃ M₁ M₂ M₃ M₄ M₅ : ℝ}
  {b₀ : ↥F → ℝ} {A₁ A₂ : List (Action w f Ω)} {J : Plane → Prop}

variable {r₀ : ℝ} {o : OutsideData m q e a r₀}

variable {ξ H₁ : ℝ}

/-- Every family of packets on the same chosen phase windows uses the
same passage, including the same exceptional set and the same kick. -/
structure Physical (dom : Domain Ω Γ) (p : Densities c) (I : Law p) (Y : H Ω) (f : Frame L) (θ : ℝ)
    (B : Inlet.Band p t) (K : Set ℝ) (C₀ : Inlet.Fibre p t → Prop)
    (τ T h M duration : ℝ) where
  S : Set Plane
  G : Plane → Plane
  v : Cut.Passage Ω
  executes : Execution dom p I Y S G v h M duration
  thin : Motion.Thin Ω S (M*h)
  selects : ∀ {ι : Type} {g : ι → ℝ → ℝ} {μ : ℝ → ℝ},
    Labels f θ B K C₀ τ T h g μ → (∀ s, |μ s| ≤ M) → (∀ s, |f.k s| ≤ M) →
    Calibration.Selection f (closure Ω) S G T h (T^6*h) M g μ

theorem Window.physical [Live I B j U] (o : OutsideData m q e a r₀)
    (band : Band f Ω E δ R) (hY : ProfileLift p Y) (hc : Cut.Clears m)
    (hcut : Cut.realizes m dom)
    (hN : 0 < N) (hn : q.MetricBound R N)
    (hr : (q.data e j).Ready K α b₀ g r M ξ) (hpr : Affordable dom B q.levels b₀ g r₀)
    (hα : α ≤ 1) (hl : 0 < l)
    (hbounds : ∀ i, ∀ v ∈ K, |deriv p.u (B.a i v)| ∈ Icc l Q)
    (hH : 1 ≤ H₁) (hm : moveBound m (1+23*N) ≤ H₁)
    (hm' : ((M+g+1)/l+1) ≤ H₁)
    (hs : PacketCut.Scale τ l Q α q.m g r M T) (he : 0 < ε)
    (hmodel : (q.data e j).Two K α b₀ τ l Q g M T ε W G')
    (hw : InverseTest I B q.levels (l*T^7/4) ε W)
    (hv : InverseTest I B q.levels (T*g/4) ε G') :
    ∀ᶠ h : ℝ in 𝓝[>] 0,
      Nonempty (Physical dom p I Y f θ B K (q.data e j).C τ T h H₁ ((α+1)*T*h)) := by
  have hT : T ∈ Ioo (0:ℝ) 1 := ⟨hs.pos,hs.small⟩
  have h₀ := Window.two_clear o band hY hc hN hn hr hpr hs hl he hw hv
  have h₁ := q.selected_rects e a band m hr.lev.inside hr.lev.compact hY hr.ap hs.pos
    hr.dp hl he hmodel
  have h₂ := q.selection e a band hr.lev.inside hr.lev.compact hT hl
    (add_nonneg hr.mp.le hr.dp.le) hm' hbounds τ
  filter_upwards [eventually_small,h₀,h₁,h₂] with h hh hclear hrect hsel
  obtain ⟨h₃,h₄⟩ := hclear
  obtain ⟨v,hv⟩ := execute (q := q) (e := e) (a := a) band hY hh.1 hcut
    ⟨hr.ap,hα⟩ hT hr.bp hpr.1 h₃ h₄ hH hm
  have ht := survivor_thin hh.1 ⟨hr.ap,hα⟩ hT hpr.1 h₃ h₄ (by positivity) hm
  exact ⟨_,_,v,hv,ht,hsel hv.moves hrect⟩

end

section
open SingleControl.CollarWave SingleControl.Signed
open Set Filter Topology
open LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Pulse.Cartesian
open scoped ContDiff

open WavePacket WavePacket.Word SingleControl.Cone.Rough Planar.ArcControl

variable {L R δ h d θ t s u : ℝ} {Ω Γ E : Set Plane} {f : Frame L} {U K : Set ℝ}
  {c : Arcs Ω Γ} {p : Densities c} {B : Inlet.Band p t}

variable {X : Plane → Plane} {A C M N ε r : ℝ} {x₀ x y : Plane} {w : Wall L U}
  {z : Scale L} {dom : Domain Ω Γ} {I : Law p} {F : Finset (Probe I)}
  {Y : H Ω} {i : Inlet.Fibre p t}

open SingleControl.Separate

variable {D G : Set Plane} {b : Coeff I} {T : ℝ}

variable {q : Window B U u} {e : Persistent dom B F U} {j : Inlet.Fibre p t}
  {m : Cut.OutwardLift p Y} {κ σ v : ℝ} {a : Aligned f c θ} {band : Band f Ω E δ R}
  {W G' : List (Leg q.levels)}

variable {H₀ : Set ℝ} {V₀ : ℝ}

variable {l g Q α β μ τ ν σ₁ σ₂ σ₃ M₁ M₂ M₃ M₄ M₅ : ℝ}
  {b₀ : ↥F → ℝ} {A₁ A₂ : List (Action w f Ω)} {J : Plane → Prop}

variable {r₀ : ℝ} {o : OutsideData m q e a r₀}

variable {ξ H₁ : ℝ}

structure Applied {U : Set ℝ} {w : Wall L U} (dom : Domain Ω Γ) (p : Densities c) (I : Law p) {F : Finset (Probe I)} (Y : H Ω) (f : Frame L) (θ : ℝ)
    (B : Inlet.Band p t) (K : Set ℝ) (C₀ : Inlet.Fibre p t → Prop) (m : Cut.OutwardLift p Y)
    (A₁ A₂ : List (Action w f Ω)) (α : ℝ) (b₀ : ↥F → ℝ) (τ T h H₁ N : ℝ) where
  v : Cut.Passage Ω
  first : ∀ y ∈ Cut.initial m.flow (closure Ω) (α*T*h),
    Clear dom p A₁ ([] : Coeff I) h T (1+23*N) y
  second : ∀ y ∈ Cut.initial m.flow (closure Ω) (T*h),
    Clear dom p A₂ (retreat b₀) h T (1+23*N) y
  executes : Execution dom p I Y (twoSurvivors dom m A₁ A₂ α b₀ T h)
    (delivery dom m A₁ A₂ α b₀ T h) v h H₁ ((α+1)*T*h)
  thin : Motion.Thin Ω (twoSurvivors dom m A₁ A₂ α b₀ T h) (H₁*h)
  selects : ∀ {ι : Type} {g : ι → ℝ → ℝ} {μ : ℝ → ℝ},
    Labels f θ B K C₀ τ T h g μ → (∀ s, |μ s| ≤ H₁) → (∀ s, |f.k s| ≤ H₁) →
    Calibration.Selection f (closure Ω) (twoSurvivors dom m A₁ A₂ α b₀ T h)
      (delivery dom m A₁ A₂ α b₀ T h) T h (T^6*h) H₁ g μ

theorem Window.execute [Live I B j U] (o : OutsideData m q e a r₀)
    (band : Band f Ω E δ R) (hY : ProfileLift p Y) (hc : Cut.Clears m)
    (hcut : Cut.realizes m dom)
    (hN : 0 < N) (hn : q.MetricBound R N)
    (hr : (q.data e j).Ready K α b₀ g r M ξ) (hpr : Affordable dom B q.levels b₀ g r₀)
    (hα : α ≤ 1) (hl : 0 < l)
    (hbounds : ∀ i, ∀ v ∈ K, |deriv p.u (B.a i v)| ∈ Icc l Q)
    (hH : 1 ≤ H₁) (hm : moveBound m (1+23*N) ≤ H₁)
    (hm' : ((M+g+1)/l+1) ≤ H₁)
    (hs : PacketCut.Scale τ l Q α q.m g r M T) (he : 0 < ε)
    (hmodel : (q.data e j).Two K α b₀ τ l Q g M T ε W G')
    (hw : InverseTest I B q.levels (l*T^7/4) ε W)
    (hv : InverseTest I B q.levels (T*g/4) ε G') :
    ∀ᶠ h : ℝ in 𝓝[>] 0,
      Nonempty (Applied dom p I Y f θ B K (q.data e j).C m
        (W.map (q.run e a band h)) (G'.map (q.run e a band h)) α b₀ τ T h H₁ N) := by
  have hT : T ∈ Ioo (0:ℝ) 1 := ⟨hs.pos,hs.small⟩
  have h₀ := Window.two_clear o band hY hc hN hn hr hpr hs hl he hw hv
  have h₁ := q.selected_rects e a band m hr.lev.inside hr.lev.compact hY hr.ap hs.pos
    hr.dp hl he hmodel
  have h₂ := q.selection e a band hr.lev.inside hr.lev.compact hT hl
    (add_nonneg hr.mp.le hr.dp.le) hm' hbounds τ
  filter_upwards [eventually_small,h₀,h₁,h₂] with h hh hclear hrect hsel
  obtain ⟨h₃,h₄⟩ := hclear
  obtain ⟨v,hv⟩ := SignedRealization.execute (q := q) (e := e) (a := a) band hY hh.1 hcut
    ⟨hr.ap,hα⟩ hT hr.bp hpr.1 h₃ h₄ hH hm
  have ht := survivor_thin hh.1 ⟨hr.ap,hα⟩ hT hpr.1 h₃ h₄ (by positivity) hm
  exact ⟨v,h₃,h₄,hv,ht,hsel hv.moves hrect⟩

end

section
open SingleControl.CollarWave SingleControl.Signed
open Set Filter Topology
open LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Pulse.Cartesian
open scoped ContDiff

open WavePacket WavePacket.Word SingleControl.Cone.Rough Planar.ArcControl

variable {L R δ h d θ t s u : ℝ} {Ω Γ E : Set Plane} {f : Frame L} {U K : Set ℝ}
  {c : Arcs Ω Γ} {p : Densities c} {B : Inlet.Band p t}

variable {X : Plane → Plane} {A C M N ε r : ℝ} {x₀ x y : Plane} {w : Wall L U}
  {z : Scale L} {dom : Domain Ω Γ} {I : Law p} {F : Finset (Probe I)}
  {Y : H Ω} {i : Inlet.Fibre p t}

open SingleControl.Separate

variable {D G : Set Plane} {b : Coeff I} {T : ℝ}

variable {q : Window B U u} {e : Persistent dom B F U} {j : Inlet.Fibre p t}
  {m : Cut.OutwardLift p Y} {κ σ v : ℝ} {a : Aligned f c θ} {band : Band f Ω E δ R}
  {W G' : List (Leg q.levels)}

variable {H₀ : Set ℝ} {V₀ : ℝ}

variable {l g Q α β μ τ ν σ₁ σ₂ σ₃ M₁ M₂ M₃ M₄ M₅ : ℝ}
  {b₀ : ↥F → ℝ} {A₁ A₂ : List (Action w f Ω)} {J : Plane → Prop}

variable {r₀ : ℝ} {o : OutsideData m q e a r₀}

variable {ξ H₁ : ℝ}

/-- The common bound H₁, probe clocks b₀, and first cut factor α
are fixed before T. The lists depend on T but not on h. -/
structure Family (m : Cut.OutwardLift p Y) (q : Window B U u) (e : Persistent dom B F U)
    (a : Aligned f c θ) (band : Band f Ω E δ R) (j : Inlet.Fibre p t) [Live I B j U]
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
    ∀ᶠ h : ℝ in 𝓝[>] 0, Nonempty (Applied dom p I Y f θ B K (q.data e j).C m
      (W.map (q.run e a band h)) (G.map (q.run e a band h)) α b₀ τ T h H₁ N)

theorem Family.physical [Live I B j U] (p₀ : Family m q e a band j K τ l Q α b₀ H₁ N) :
    ∀ᶠ T : ℝ in 𝓝[>] 0, ∀ᶠ h : ℝ in 𝓝[>] 0,
      Nonempty (Physical dom p I Y f θ B K (q.data e j).C τ T h H₁ ((α+1)*T*h)) := by
  filter_upwards [p₀.all] with T ht
  obtain ⟨W,G,hg⟩ := ht
  filter_upwards [hg] with h hh
  obtain ⟨d⟩ := hh
  exact ⟨_,_,d.v,d.executes,d.thin,d.selects⟩

theorem Window.uniform [Live I B j U] (o : OutsideData m q e a r₀)
    (band : Band f Ω E δ R) (hY : ProfileLift p Y) (hc : Cut.Clears m)
    (hcut : Cut.realizes m dom)
    (hr : (q.data e j).Ready K α b₀ g r M ξ) (hpr : Affordable dom B q.levels b₀ g r₀)
    (hα : α ≤ 1) (hl : 0 < l) (hQ : 0 < Q)
    (hb : ∀ i, ∀ v ∈ K, |deriv p.u (B.a i v)| ∈ Icc l Q)
    (words : ∀ᶠ T : ℝ in 𝓝[>] 0, PacketCut.Scale τ l Q α q.m g r M T ∧
      ∃ ε > 0, ∃ W G : List (Leg q.levels), (q.data e j).Two K α b₀ τ l Q g M T ε W G ∧
        InverseTest I B q.levels (l*T^7/4) ε W ∧ InverseTest I B q.levels (T*g/4) ε G) :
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
  exact ⟨W,G,Window.execute o band hY hc hcut hN hn hr hpr hα hl hb h₁ h₄ h₅ hs he
    hmodel hi hg⟩

end

section
open SingleControl.CollarWave SingleControl.Signed
open Set Filter Topology
open LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Pulse.Cartesian
open scoped ContDiff

open WavePacket WavePacket.Word SingleControl.Cone.Rough Planar.ArcControl

variable {L R δ h d θ t s u : ℝ} {Ω Γ E : Set Plane} {f : Frame L} {U K : Set ℝ}
  {c : Arcs Ω Γ} {p : Densities c} {B : Inlet.Band p t}

variable {X : Plane → Plane} {A C M N ε r : ℝ} {x₀ x y : Plane} {w : Wall L U}
  {z : Scale L} {dom : Domain Ω Γ} {I : Law p} {F : Finset (Probe I)}
  {Y : H Ω} {i : Inlet.Fibre p t}

open SingleControl.Separate

variable {D G : Set Plane} {b : Coeff I} {T : ℝ}

variable {q : Window B U u} {e : Persistent dom B F U} {j : Inlet.Fibre p t}
  {m : Cut.OutwardLift p Y} {κ σ v : ℝ} {a : Aligned f c θ} {band : Band f Ω E δ R}
  {W G' : List (Leg q.levels)}

variable {H₀ : Set ℝ} {V₀ : ℝ}

variable {l g Q α β μ τ ν σ₁ σ₂ σ₃ M₁ M₂ M₃ M₄ M₅ : ℝ}
  {b₀ : ↥F → ℝ} {A₁ A₂ : List (Action w f Ω)} {J : Plane → Prop}

variable {r₀ : ℝ} {o : OutsideData m q e a r₀}

variable {ξ H₁ : ℝ}

variable {ι : Type} {A₀ : ι → ℝ → ℝ} {μ₀ : ℝ → ℝ} {C₀ : Inlet.Fibre p t → Prop}

theorem Window.bounded (q : Window B U u) (e : Persistent dom B F U) :
    ∃ N, ∀ i, ∀ t ∈ q.levels, ‖(weights I B i t,t)‖ ≤ N := by
  let := Classical.choice (finite_branches B)
  obtain ⟨N,hN⟩ := WavePacket.Word.weight_bound isCompact_Icc (q.inside.trans e.inside)
    (smooth_weight I B (Subset.refl _))
  exact ⟨N,fun i t ht => hN i t (Ioo_subset_Icc_self ht)⟩

theorem Window.family (q : Window B U u) (e : Persistent dom B F U)
    (a : Aligned f c θ) (band : Band f Ω E δ R) (hY : ProfileLift p Y)
    (j : Inlet.Fibre p t) [Live I B j U] (hτ : 0 < τ) (ha : 2*τ < Real.pi) :
    ∃ (m : Cut.OutwardLift p Y) (L₀ L₁ l Q α : ℝ) (b₀ : ↥F → ℝ) (H₁ N : ℝ),
      u ∈ Ioo L₀ L₁ ∧ Family m q e a band j (Icc L₀ L₁) τ l Q α b₀ H₁ N := by
  let := Classical.choice (finite_branches B)
  obtain ⟨m,hcut,hc,k,hk⟩ := Signed.cleared_cut dom hY
  obtain ⟨r₀,hr₀,⟨o⟩⟩ := outside_data hk q e a band
  let g := q.m / 20
  have hg : 0 < g := by unfold g; linarith [q.positive]
  have hm : 10*g < q.m := by unfold g; linarith [q.positive]
  obtain ⟨l,hl,Q,hQ,hb⟩ := q.slopes (e := e)
  obtain ⟨D,hD,hprep⟩ := q.probe_budget e hg hr₀
  obtain ⟨N,hN⟩ := q.bounded e
  obtain ⟨α,b₀,r,M,ξ,L₀,L₁,hα,hb₀,h₀,h₁,hr,hw⟩ :=
    Edge.two_cuts (q.data e j) hN hg hm zero_lt_one (fun _ => D) (fun _ _ _ => hD)
      hτ ha hl hQ
  have hpr := hprep b₀ hr.bp hb₀
  have he := Window.uniform (τ := τ) o band hY hc hcut hr hpr hα.le hl hQ
    (fun i t ht => hb i t (Ioo_subset_Icc_self (hr.lev.inside ht)))
  obtain ⟨H₁,N',hf⟩ := he (by
    filter_upwards [hw] with T ht
    obtain ⟨ε,he,W,G,_,_,hW,hi,hj⟩ := ht.2.exists
    exact ⟨ht.1,ε,he.pos,W,G,hW,hi,hj⟩)
  exact ⟨m,L₀,L₁,l,Q,α,b₀,H₁,N',⟨h₀,h₁⟩,hf⟩

end

end SingleControl.SignedRealization
