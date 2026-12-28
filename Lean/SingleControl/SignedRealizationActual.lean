module
public import SingleControl.SignedRealizationProbeFlow

/-! # Bringing the signed probes to and from shifted collar positions -/

@[expose] public noncomputable section
namespace SingleControl.SignedRealization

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

variable {ho : IsOpen U} {hs : U ⊆ Ioo B.low B.high}
  {a : Aligned f c θ} {P : Projection (I.wall a B ho hs) z f R}

theorem site_dist (a : Aligned f c θ) (B : Inlet.Band p t) (i : Inlet.Fibre p t)
    (hu : u ∈ Ioo B.low B.high) (hd : 0 ≤ d) :
    dist (site B i u d) (c.ξ (B.a i u)) ≤ d := by
  let s := Aligned.branch θ B i u
  have hn : ‖f.n s‖ ≤ 1 := by
    rw [Prod.norm_def,max_le_iff,Real.norm_eq_abs,Real.norm_eq_abs,abs_le,abs_le]
    constructor <;> constructor <;> nlinarith [f.unit s,sq_nonneg (f.n s).1,sq_nonneg (f.n s).2]
  rw [← a.site B i hu d,Frame.chart,dist_eq_norm,Aligned.branch,
    a.point _ (Ioo_subset_Icc_self (Aligned.interior B i hu)),sub_right_comm,sub_self,
    zero_sub,norm_neg,norm_smul,Real.norm_eq_abs,abs_of_nonneg hd]
  exact mul_le_of_le_one_right hd hn

theorem approach (a : Aligned f c θ) (hu : u ∈ Ioo B.low B.high)
    (hd : d ∈ Ioc 0 (r/2)) (hx : dist x (site B i u d) ≤ C*h) (hh : C*h < r/2) :
    dist x (c.ξ (B.a i u)) ≤ r :=
  (dist_triangle _ _ _).trans ((add_le_add (hx.trans hh.le)
    ((site_dist a B i hu hd.1.le).trans hd.2)).trans_eq (add_halves _))

structure Anchor (P : Projection (I.wall a B ho hs) z f R)
    (i : Inlet.Fibre p t) (u d h M : ℝ) : Prop where
  shell_mem : ∀ x, dist x (site B i u d) ≤ M*h → x ∈ shell f (R/4)
  chart : ∀ x ∈ Ω, dist x (site B i u d) ≤ M*h → ∀ S,
    OnBranch B U i R h x S ↔ P.scaled h x ∈ S

theorem Anchor.locate (e : Anchor P i u d h M) (band : Band f Ω E δ R) (hh : 0 < h)
    (hx : dist x (site B i u d) ≤ M*h) (hy : 0 < (P.scaled h x).2)
    {S : Set Plane} (hv : P.scaled h x ∈ S) :
    x ∈ Ω ∧ OnBranch B U i R h x S := by
  have hr := (P.side band hh (e.shell_mem x hx)).mpr hy
  exact ⟨hr,(e.chart x hr hx _).mpr hv⟩

theorem Anchor.read (e : Anchor P i u d h M) (band : Band f Ω E δ R)
    (hx : dist x (site B i u d) ≤ M*h) (hy : OnBranch B U i R h x {y}) :
    P.scaled h x = y := (e.chart x (hy.region a band hs).1 hx _).mp hy

theorem anchors (a : Aligned f c θ) (band : Band f Ω E δ R) (ho : IsOpen U)
    (hs : U ⊆ Ioo B.low B.high) (hc : IsCompact K) (hk : K ⊆ U) (M : ℝ) :
    ∃ (z : Scale L) (P : Projection (I.wall a B ho hs) z f R),
      (I.wall a B ho hs).Matches z K ∧
      ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ i, ∀ u ∈ K, ∀ d ∈ Ioc 0 (R/8), Anchor P i u d h M := by
  let w := I.wall a B ho hs
  obtain ⟨V,hv,hk',hs',hc'⟩ := exists_open_between_and_isCompact_closure hc ho hk
  obtain ⟨z,hz⟩ := w.regularize hc' hs'
  obtain ⟨P⟩ := projection_exists band w z
  have hw : w.Matches z K := fun s h => hz s (subset_closure (hk' h))
  have he := exact_eventually P band hc hv hk' (subset_closure.trans hs')
    (fun _ ht => hz _ (subset_closure ht)) M
  refine ⟨z,P,hw,?_⟩
  filter_upwards [he,retained_eventually a band ho hs hc hk M,
    room_eventually P band M zero_lt_one] with h h₁ h₂ h₃
  intro i u hu d hd
  obtain ⟨hx,hx',_⟩ := incident P band hw ((a.speed B ho hs i (hk hu)).symm ▸ hu) hd h
  rw [a.site B i (hs (hk hu))] at hx hx'
  have h₄ := (h₃ _ hx hx').thick
  exact ⟨h₄,fun _ hy hm _ => exact_branch a band ho hs hk P h₁ h₂ hu hd ⟨hy,h₄ _ hm⟩ hm⟩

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

variable {ho : IsOpen U} {hs : U ⊆ Ioo B.low B.high}
  {a : Aligned f c θ} {P : Projection (I.wall a B ho hs) z f R}

variable {m : Cut.OutwardLift p Y} {κ σ : ℝ} {J : Plane → Prop}

def CutTest (dom : Domain Ω Γ) (m : Cut.OutwardLift p Y) (B : Inlet.Band p t)
    (U K : Set ℝ) (R h C M T r ε σ : ℝ) : Prop :=
  ∀ i, ∀ u ∈ K, ∀ d ∈ Ioc 0 σ, ∀ x, dist x (site B i u d) ≤ C*h →
  ∀ y, OnBranch B U i R h x {y} →
    let field := r • B.Xtest i (Separate.Y dom p) u
    let q := m.flow.Φ (r*T*h) x
    dist q (site B i u d) ≤ M*h ∧
    (PacketCut.Lost field y T ε → x ∉ Cut.initial m.flow (closure Ω) (r*T*h)) ∧
    ∀ κ > 0, ∀ J, PacketCut.Cut field y T κ ε J →
      x ∈ Cut.initial m.flow Ω (r*T*h) ∧ OnBranch B U i R h q {z | J z}

theorem cut_test (I : Law p) (a : Aligned f c θ) (band : Band f Ω E δ R) (ho : IsOpen U)
    (hs : U ⊆ Ioo B.low B.high) (hc : IsCompact K) (hk : K ⊆ U)
    (dom : Domain Ω Γ) (hY : ProfileLift p Y) (m : Cut.OutwardLift p Y)
    (hT : 0 < T) (hr : 0 < r) (he : 0 < ε) (C : ℝ) :
    ∃ M ≥ C, ∃ σ > 0, ∀ᶠ h : ℝ in 𝓝[>] 0, CutTest dom m B U K R h C M T r ε σ := by
  let M := |r*T| * m.A + C
  have hA : 0 ≤ m.A := (norm_nonneg _).trans (m.flow.bounded 0)
  have hM : C ≤ M := le_add_of_nonneg_left (by positivity)
  obtain ⟨z,P,hz,hP⟩ := anchors (I := I) a band ho hs hc hk M
  obtain ⟨ρ,hρ,ht⟩ := cut_expansion band hz hk dom hY m P T r he
  refine ⟨M,hM,min (ρ/2) (R/8),lt_min (half_pos hρ) (by linarith [band.positive]),?_⟩
  filter_upwards [hP,ht,eventually_small,below_eventually C (half_pos hρ)] with h h₀ h₁ hh hc'
  intro i u hu d hd x hx y hy
  have h₂ := h₀ i u hu d ⟨hd.1,hd.2.trans (min_le_right _ _)⟩
  have h₃ := h₁ i u hu x (approach a (hs (hk hu)) ⟨hd.1,hd.2.trans (min_le_left _ _)⟩ hx hc')
  rw [h₂.read band (hx.trans (mul_le_mul_of_nonneg_right hM hh.1.le)) hy] at h₃
  have h₄ (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
      dist (shortPath m.flow (r*T) h x s) (site B i u d) ≤ M*h := by
    unfold M
    rw [add_mul]
    exact (dist_triangle _ x _).trans (add_le_add (short_dist m.flow _ hh.1 _ hs) hx)
  have h₅ := h₃ 1 (right_mem_Icc.mpr zero_le_one)
  have h₆ := h₄ 1 (right_mem_Icc.mpr zero_le_one)
  rw [short_end,one_smul] at h₅
  rw [short_end] at h₆
  have hp : 0 < r*T*h := mul_pos (mul_pos hr hT) hh.1
  refine ⟨h₆,?_,?_⟩
  · intro lost live
    have hn := P.closed_depth band hh.1 (live _ (right_mem_Icc.mpr hp.le)) (h₂.shell_mem _ h₆)
    exact (lost _ h₅).not_ge hn
  intro κ hκ J hJ
  have h₇ (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : shortPath m.flow (r*T) h x s ∈ Ω :=
    (P.side band hh.1 (h₂.shell_mem _ (h₄ s hs))).mpr (hκ.trans (hJ.1 s hs _ (h₃ s hs)).1)
  have h₈ := h₇ 1 (right_mem_Icc.mpr zero_le_one)
  rw [short_end] at h₈
  refine ⟨?_,(h₂.chart _ h₈ h₆ _).mpr (hJ.2 _ h₅)⟩
  intro s hs
  have h₉ := h₇ (s/(r*T*h)) ⟨div_nonneg hs.1 hp.le,(div_le_one hp).mpr hs.2⟩
  rwa [shortPath,mul_div_cancel₀ _ hp.ne'] at h₉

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

variable {ho : IsOpen U} {hs : U ⊆ Ioo B.low B.high}
  {a : Aligned f c θ} {P : Projection (I.wall a B ho hs) z f R}

def ProbeTest (dom : Domain Ω Γ) (B : Inlet.Band p t) (U K : Set ℝ) (b : Coeff I)
    (R h C M T ε σ : ℝ) : Prop :=
  ∀ i, ∀ u ∈ K, ∀ d ∈ Ioc 0 σ, ∀ x, dist x (site B i u d) ≤ C*h →
  ∀ y, OnBranch B U i R h x {y} →
  ∀ κ > 0, ∀ J, PacketCut.Across (vectors dom B i u b) y T κ ε J →
    let q := probeWalk dom p h (times T b) x
    shortTracks dom p h Ω (times T b) x ∧ dist q (site B i u d) ≤ M*h ∧
      OnBranch B U i R h q {z | J z}

theorem probe_test (a : Aligned f c θ) (band : Band f Ω E δ R) (ho : IsOpen U)
    (hs : U ⊆ Ioo B.low B.high) (hc : IsCompact K) (hk : K ⊆ U)
    (dom : Domain Ω Γ) (b : Coeff I) (T : ℝ) (he : 0 < ε) (C : ℝ) :
    ∃ M ≥ C, ∃ σ > 0, ∀ᶠ h : ℝ in 𝓝[>] 0, ProbeTest dom B U K b R h C M T ε σ := by
  let M := travel dom p (times T b) + C
  have hM : C ≤ M := le_add_of_nonneg_left (travel_nonneg _ _ _)
  obtain ⟨z,P,hz,hP⟩ := anchors (I := I) a band ho hs hc hk M
  obtain ⟨ρ,hρ,ht⟩ := probe_expansion band hz hk dom T b P he
  refine ⟨M,hM,min (ρ/2) (R/8),lt_min (half_pos hρ) (by linarith [band.positive]),?_⟩
  filter_upwards [hP,ht,eventually_small,below_eventually C (half_pos hρ)] with h h₀ h₁ hh hc'
  intro i u hu d hd x hx y hy κ hκ J hJ
  have h₂ := h₀ i u hu d ⟨hd.1,hd.2.trans (min_le_right _ _)⟩
  have h₃ := h₁ i u hu x (approach a (hs (hk hu)) ⟨hd.1,hd.2.trans (min_le_left _ _)⟩ hx hc')
  unfold ProbeFollows at h₃
  rw [h₂.read band (hx.trans (mul_le_mul_of_nonneg_right hM hh.1.le)) hy] at h₃
  have h₄ : shortTracks dom p h {q | dist q (site B i u d) ≤ M*h} (times T b) x := by
    apply traces_mono (traces_distance dom p (times T b) hh.1 x)
    intro q hq
    change _ ≤ (_ + C) * h
    rw [add_mul]
    exact (dist_triangle _ x _).trans (add_le_add hq hx)
  have h₅ : shortTracks dom p h Ω (times T b) x := by
    apply traces_mono (traces_inter h₄ h₃.1)
    rintro q ⟨hq,v,hv,hq'⟩
    exact (P.side band hh.1 (h₂.shell_mem _ hq)).mpr (hκ.trans (hJ.1 v hv _ hq').1)
  exact ⟨h₅,traces_end h₄,(h₂.chart _ (traces_end h₅) (traces_end h₄) _).mpr (hJ.2 _ h₃.2)⟩

/-- The forward physical field is the negative of the backward probe field. -/
def advancing {F : Finset (Probe I)} (b : ↥F → ℝ) : Coeff I :=
  Finset.univ.toList.map fun k => (k.val,-b k)

def retreat {F : Finset (Probe I)} (b : ↥F → ℝ) : Coeff I :=
  Finset.univ.toList.reverse.map fun k => (k.val,b k)

theorem vectors_advance (dom : Domain Ω Γ) (B : Inlet.Band p t) (i : Inlet.Fibre p t)
    (u : ℝ) (b : ↥F → ℝ) :
    vectors dom B i u (advancing b) = PacketCut.Probe (inputs dom B F) b i u := by
  simp only [vectors,advancing,PacketCut.Probe,List.map_map,Function.comp_def,neg_neg,inputs]

theorem vectors_retreat (dom : Domain Ω Γ) (B : Inlet.Band p t) (i : Inlet.Fibre p t)
    (u : ℝ) (b : ↥F → ℝ) :
    vectors dom B i u (retreat b) = PacketCut.undo (PacketCut.Probe (inputs dom B F) b i u) := by
  simp only [vectors,retreat,PacketCut.Probe,PacketCut.undo,List.map_map,List.map_reverse,
    Function.comp_def,neg_smul,inputs]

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

theorem times_retreat (b : ↥F → ℝ) (T h : ℝ) :
    times h (times T (retreat b)) = schedule F b (T*h) := by
  simp only [times,retreat,schedule,List.map_map,Function.comp_def,mul_comm,mul_left_comm]

theorem advance_list (dom : Domain Ω Γ) (p : Densities c) {I : Law p} (b : Coeff I) (x : Plane) :
    advance dom p b x =
      walk dom p (b.reverse.map fun m => (m.1,-m.2)) x := by
  have h (P Q : Coeff I) (y : Plane) :
      walk dom p (P++Q) y = walk dom p Q (walk dom p P y) := by
    induction P generalizing y with
    | nil => rfl
    | cons e l ih => rcases e with ⟨k,r⟩; exact ih _
  induction b with
  | nil => rfl
  | cons e l ih =>
    rcases e with ⟨k,r⟩
    rw [List.reverse_cons,List.map_append,h,advance,Function.comp_apply,ih]
    rfl

theorem push_advance (dom : Domain Ω Γ) (p : Densities c) {I : Law p} {F : Finset (Probe I)} (b : ↥F → ℝ) (T h : ℝ) (x : Plane) :
    probeWalk dom p h (times T (advancing b)) x = advance dom p (schedule F b (T*h)) x := by
  rw [advance_list,probeWalk]
  simp only [times,advancing,schedule,List.map_reverse,List.reverse_reverse,List.map_map,
    Function.comp_def,mul_neg,mul_comm,mul_left_comm]

theorem away (dom : Domain Ω Γ) (c : Arcs Ω Γ) : Ω ⊆ (Reversal.inlet c)ᶜ := by
  rintro _ hx ⟨s,hs,rfl⟩
  exact (c.frontier_mem dom (Or.inl hs)).2 (dom.isOpen.interior_eq.symm ▸ hx)

theorem schedule_clear {b₀ : ↥F → ℝ} (hb : ∀ k, 0 < b₀ k) (hh : 0 < h) (ht : 0 < T)
    (he : ∀ x ∈ D, shortTracks dom p h (Reversal.inlet c)ᶜ (times T (retreat b₀)) x) :
    path_clear dom p D (schedule F b₀ (T*h)) := by
  rw [← times_retreat]
  apply traces_clear _ hh he
  intro m hm
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hm
  obtain ⟨k',_,rfl⟩ := List.mem_map.mp hk
  exact mul_pos (hb _) ht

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

theorem OnBranch.site (B : Inlet.Band p t) (i : Inlet.Fibre p t) (h : ℝ)
    (hv : v ∈ U) (hd : d ∈ Ioc 0 (R/8)) :
    OnBranch B U i R h (site B i v d) {position B i h v d} :=
  ⟨v,hv,d,⟨hd.1,by linarith [hd.1,hd.2]⟩,rfl,rfl⟩

/-- A word with a backward test for every depth above κ. -/
def InverseTest (I : Law p) (B : Inlet.Band p t) (K : Set ℝ) (κ ε : ℝ) (W : List (Leg U)) :=
  ∀ i, ∀ v ∈ K, ∀ z : Plane, κ ≤ z.2 →
    PacketCut.Robust (weights I B i v,v) (PacketCut.inverse W) z (κ/8) ε (fun y => κ/8 < y.2)

theorem Realizes.backward {A : List (Action w f Ω)} {W : List (Leg U)}
    (hw : Realizes I B K R h 0 M (κ/8) ε W A) (hb : InverseTest I B K κ ε W)
    (hk : K ⊆ U) (hv : v ∈ K) (hd : d ∈ Ioc 0 (R/8))
    (hy : κ ≤ (position B i h v d).2) :
    ∃ y, Walk (-1) Ω A.reverse (site B i v d) y ∧ dist y (site B i v d) ≤ M*h ∧
      OnBranch B U i R h y {z | κ/8 < z.2 ∧ dist z (position B i h v d) ≤ 23} := by
  obtain ⟨y,hw',_⟩ := hw i v hv d hd _ (by simp) _ (OnBranch.site B i _ (hk hv) hd)
    true _ (hb _ _ hv _ hy)
  exact ⟨y,hw'.mono (fun _ h => h.1),hw'.ends.2.2⟩

namespace Window
variable (q : Window B U u) (e : Persistent dom B F U) (a : Aligned f c θ)
  (band : Band f Ω E δ R) (m : Cut.OutwardLift p Y)

include e a band in
theorem initial_depth (hk : K ⊆ q.levels) (hc : IsCompact K) (hY : ProfileLift p Y)
    (hr : 0 < r) (hT : 0 < T) (hκ : κ < r*T*q.m) :
    ∃ σ > 0, σ ≤ R/8 ∧ ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ i, ∀ v ∈ K, ∀ d ∈ Ioc 0 σ,
      site B i v d ∈ Cut.initial m.flow (closure Ω) (r*T*h) →
        κ ≤ (position B i h v d).2 := by
  have h₀ := q.sub.trans e.inside
  obtain ⟨_,_,σ,hσ,ht⟩ := cut_test I a band isOpen_Ioo h₀ hc hk dom hY m
    hT hr (sub_pos.mpr hκ) 0
  refine ⟨min σ (R/8),lt_min hσ (by linarith [band.positive]),min_le_right _ _,?_⟩
  filter_upwards [ht] with h h₁
  intro i v hv d hd hx
  by_contra! hh
  have h₂ := h₁ i v hv d ⟨hd.1,hd.2.trans (min_le_left _ _)⟩ _ (by simp) _
    (OnBranch.site B i _ (hk hv) ⟨hd.1,hd.2.trans (min_le_right _ _)⟩)
  have he : (B.Xtest i (Separate.Y dom p) v).2 ≤ -q.m := by
    change -v * |deriv p.u (B.a i v)| ≤ -q.m
    rw [neg_mul]
    exact neg_le_neg (q.flux i v (Ioo_subset_Icc_self (hk hv)))
  exact h₂.2.1 (PacketCut.outward hT hr he (by linarith)) hx

end Window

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

namespace Window
variable (q : Window B U u) (e : Persistent dom B F U) (a : Aligned f c θ)
  (band : Band f Ω E δ R)

include e in
theorem slopes : ∃ l > 0, ∃ M > 0, ∀ i, ∀ v ∈ Icc q.left q.right,
    |deriv p.u (B.a i v)| ∈ Icc l M := by
  let := Classical.choice (finite_branches B)
  let G := fun i v => |deriv p.u (B.a i v)|
  let S := ⋃ i, G i '' Icc q.left q.right
  have hs : IsCompact S := isCompact_iUnion fun i =>
    isCompact_Icc.image_of_continuousOn (((smooth_deriv p.smooth_u).continuous.comp_continuousOn
      ((B.smooth i).continuousOn.mono (q.inside.trans e.inside))).abs)
  have hp : ∀ v ∈ S, 0 < (id v : ℝ) := by
    intro v hv
    obtain ⟨i,y,hy,rfl⟩ := mem_iUnion.mp hv
    exact abs_pos.mpr (B.slope_ne i (e.inside (q.inside hy)))
  obtain ⟨l,hl,hl'⟩ := hs.exists_forall_le' continuousOn_id hp
  obtain ⟨M,hM⟩ := hs.exists_bound_of_continuousOn (f := id) continuousOn_id
  refine ⟨l,hl,|M|+1,by positivity,?_⟩
  intro i v hv
  have he : G i v ∈ S := mem_iUnion.mpr ⟨i,v,hv,rfl⟩
  refine ⟨hl' _ he,?_⟩
  have hx : |G i v| ≤ M := hM _ he
  exact (le_abs_self _).trans (hx.trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)))

def inverseSite (f : Frame L) (θ : ℝ) (B : Inlet.Band p t) (i : Inlet.Fibre p t)
    (y : Plane) : Plane := f.chart (θ + B.a i y.1) (y.2 / |deriv p.u (B.a i y.1)|)

theorem inverse_smooth (hs : U ⊆ Ioo B.low B.high) (i : Inlet.Fibre p t) (f : Frame L)
    (θ : ℝ) (D : Set Plane) (hd : ∀ y ∈ D, y.1 ∈ U) :
    ContDiffOn ℝ ∞ (inverseSite f θ B i) D := by
  have ha := ((B.smooth i).mono hs).comp contDiff_fst.contDiffOn hd
  have hn := (smooth_deriv p.smooth_u).comp_contDiffOn ha
  have he := hn.abs (fun y hy => B.slope_ne i (hs (hd y hy)))
  have ht := (contDiffOn_const (c := θ)).add ha
  exact (f.smooth_point.comp_contDiffOn ht).sub
    ((contDiff_snd.contDiffOn.div he (fun y hy => abs_ne_zero.mpr (B.slope_ne i (hs (hd y hy))))).smul
      (f.smooth_normal.comp_contDiffOn ht))

theorem inverse_position (a : Aligned f c θ) (hv : v ∈ Ioo B.low B.high) (hh : 0 < h)
    (i : Inlet.Fibre p t) (d : ℝ) :
    inverseSite f θ B i (h • position B i h v d) = site B i v d := by
  simp only [inverseSite,position,Prod.smul_mk,smul_eq_mul,mul_div_cancel₀ _ hh.ne',
    mul_div_cancel_left₀ _ (abs_ne_zero.mpr (B.slope_ne i hv))]
  exact a.site B i hv d

end Window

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

namespace Window
variable (q : Window B U u) (e : Persistent dom B F U) (a : Aligned f c θ)
  (band : Band f Ω E δ R)

def MetricBound (q : Window B U u) (R M : ℝ) : Prop :=
  ∀ i, ∀ v ∈ q.levels, ∀ d ∈ Ioo 0 (R/4), ∀ y ∈ q.levels, ∀ d' ∈ Ioo 0 (R/4),
    ∀ h > 0, dist (site B i v d) (site B i y d') ≤
      M*(h*dist (position B i h v d) (position B i h y d'))

include e a in
theorem metric (R : ℝ) (hr : 0 < R) : ∃ M > 0, q.MetricBound R M := by
  let := Classical.choice (finite_branches B)
  obtain ⟨_,_,C,hC,hs⟩ := q.slopes (e := e)
  let S := Icc q.left q.right ×ˢ Icc 0 (C*R)
  have hc : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hv : Convex ℝ S := (convex_Icc _ _).prod (convex_Icc _ _)
  have ht (i : Inlet.Fibre p t) :=
    (inverse_smooth (q.inside.trans e.inside) i f θ S (fun _ h => h.1)).exists_lipschitzOnWith
      (by simp) hv hc
  choose N hN using ht
  obtain ⟨M,hM⟩ := (Set.finite_range (fun i => (N i : ℝ))).bddAbove
  have hm (i) : (N i : ℝ) ≤ |M|+1 := (hM (Set.mem_range_self i)).trans
    ((le_abs_self M).trans (le_add_of_nonneg_right zero_le_one))
  refine ⟨|M|+1,by positivity,?_⟩
  intro i v hv d hd y hy d' hd' h hh
  have hi (t e) (ht : t ∈ q.levels) (he : e ∈ Ioo 0 (R/4)) :
      h • position B i h t e ∈ S := by
    simp only [position,Prod.smul_mk,smul_eq_mul,mul_div_cancel₀ _ hh.ne']
    exact ⟨Ioo_subset_Icc_self ht,mul_nonneg (abs_nonneg _) he.1.le,
      mul_le_mul (hs i t (Ioo_subset_Icc_self ht)).2 (by linarith [he.2]) he.1.le hC.le⟩
  have h' := (hN i).dist_le_mul _ (hi v d hv hd) _ (hi y d' hy hd')
  rw [inverse_position a (e.inside (q.sub hv)) hh,inverse_position a (e.inside (q.sub hy)) hh,
    dist_eq_norm (h • _),← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos hh,← dist_eq_norm] at h'
  exact h'.trans (mul_le_mul_of_nonneg_right (hm i) (mul_nonneg hh.le dist_nonneg))

theorem MetricBound.close {q : Window B U u} (hm : q.MetricBound R M) (hM : 0 < M)
    (hh : 0 < h) (hv : v ∈ q.levels) (hd : d ∈ Ioc 0 (R/8))
    (hy : OnBranch B q.levels i R h y {z | κ < z.2 ∧ dist z (position B i h v d) ≤ 23}) :
    dist y (site B i v d) ≤ (23*M)*h := by
  obtain ⟨w,hw,d',hd',rfl,_,hdist⟩ := hy
  have he := hm i w hw d' hd' v hv d ⟨hd.1,by linarith [hd.1,hd.2]⟩ _ hh
  exact he.trans ((mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hdist hh.le) hM.le).trans_eq (by ring))

end Window

end

end SingleControl.SignedRealization
