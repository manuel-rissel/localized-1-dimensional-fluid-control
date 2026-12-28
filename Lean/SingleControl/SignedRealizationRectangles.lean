module
public import SingleControl.SignedRealizationOutside

/-! # Selection by two cuts, reversed waves and prescribed probes -/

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

def Clear (dom : Domain Ω Γ) (p : Densities c) {I : Law p} (A : List (Action w f Ω))
    (b : Coeff I) (h T M : ℝ) (x : Plane) :=
  ∃ y, Walk (-1) (Reversal.inlet c)ᶜ A.reverse x y ∧ dist y x ≤ M*h ∧
    shortTracks dom p h (Reversal.inlet c)ᶜ (times T b) y

theorem Window.central (q : Window B U u) (e : Persistent dom B F U)
    (a : Aligned f c θ) (band : Band f Ω E δ R) (m : Cut.OutwardLift p Y)
    (hk : K ⊆ q.levels) (hc : IsCompact K) (hY : ProfileLift p Y)
    (hr : 0 < r) (hT : 0 < T) (hκ : κ ∈ Ioo (0:ℝ) 1) (hcut : κ < r*T*q.m)
    (hε : 0 < ε) (hM : 0 < M) (hm : q.MetricBound R M)
    (W : List (Leg q.levels)) (hw : InverseTest I B K κ ε W)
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

theorem OnBranch.point (h' : OnBranch B U i R h x {q | J q}) :
    ∃ y, OnBranch B U i R h x {y} ∧ J y := by
  obtain ⟨v,hv,d,hd,hx,he⟩ := h'
  exact ⟨_,⟨v,hv,d,hd,hx,rfl⟩,he⟩

theorem Realizes.forward {W : List (Leg U)}
    (ha : Realizes I B K R h C M κ ε W A₁) (hv : v ∈ K) (hd : d ∈ Ioc 0 (R/8))
    (hx : dist x (site B i v d) ≤ C*h) (h₀ : OnBranch B U i R h x {y})
    (hr : PacketCut.Robust (weights I B i v,v) W y κ ε J) :
    dist (Signed.forward_waves A₁ x) (site B i v d) ≤ M*h ∧
    ∃ z, OnBranch B U i R h (Signed.forward_waves A₁ x) {z} ∧ J z := by
  obtain ⟨z,hw,hz⟩ := ha i _ hv _ hd x hx y h₀ false J hr
  have he : Signed.forward_waves A₁ x = z := hw.finish
  rw [he]
  exact ⟨hw.ends.2.2.1,hz.point⟩

theorem CutTest.at_one (hc : CutTest dom m B U K R h C M T 1 ε σ)
    (hv : v ∈ K) (hd : d ∈ Ioc 0 σ) (hx : dist x (site B i v d) ≤ C*h)
    (hy : OnBranch B U i R h x {y}) :
    (PacketCut.Lost (B.Xtest i (Separate.Y dom p) v) y T ε →
      x ∉ Cut.initial m.flow Ω (T*h)) ∧
    ∀ κ > 0, ∀ J, PacketCut.Cut (B.Xtest i (Separate.Y dom p) v) y T κ ε J →
      x ∈ Cut.initial m.flow Ω (T*h) ∧
      OnBranch B U i R h (m.flow.Φ (T*h) x) {z | J z} := by
  have h₀ := hc i _ hv _ hd x hx y hy
  simp only [one_smul,one_mul] at h₀
  exact ⟨fun hl hh => h₀.2.1 hl (fun _ ht => subset_closure (hh _ ht)),h₀.2.2⟩

theorem finish_second [Live I B j U] {w : Wall L q.levels} {A : List (Action w f Ω)}
    (hg : Realizes I B K R h M₃ M₄ (T*g/4/8) ε G' A)
    (hc : CutTest dom m B q.levels K R h M₄ M₅ T 1 ε σ)
    (hv : v ∈ K) (hd : d ∈ Ioc 0 (R/8)) (hd' : d ∈ Ioc 0 σ)
    (hx : dist x (site B i v d) ≤ M₃*h) (hy : OnBranch B q.levels i R h x {y})
    (hr : PacketCut.Robust (weights I B i v,v) G' y (T*g/4/8) ε ((q.data e j).Final T g M ε i v)) :
    let z := Signed.forward_waves A x
    (z ∈ Cut.initial m.flow Ω (T*h) ↔ (q.data e j).C i) ∧
    ((q.data e j).C i → OnBranch B q.levels i R h (m.flow.Φ (T*h) z)
      {p | |p.2-1| ≤ T*(M+g)}) := by
  obtain ⟨hm,z,hz,hs,hl⟩ := hg.forward hv hd hx hy hr
  obtain ⟨hn,hc'⟩ := hc.at_one hv hd' hm hz
  have hlive (h : (q.data e j).C i) := hc' _ (by norm_num : (0:ℝ) < 1/2) _ (hs h)
  exact ⟨⟨fun h => Classical.byContradiction fun h' => hn (hl h') h,fun h => (hlive h).1⟩,
    fun h => (hlive h).2⟩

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

variable {w : Wall L q.levels} {A₁ A₂ : List (Action w f Ω)}

def delivery (dom : Domain Ω Γ) (m : Cut.OutwardLift p Y) {w : Wall L U}
    (A₁ A₂ : List (Action w f Ω)) (α : ℝ) (b₀ : ↥F → ℝ) (T h : ℝ) :=
  transport dom m (T*h) A₂ (schedule F b₀ (T*h)) ∘
    (m.flow.Φ (α*T*h) ∘ Signed.forward_waves A₁)

def twoSurvivors (dom : Domain Ω Γ) (m : Cut.OutwardLift p Y) {w : Wall L U}
    (A₁ A₂ : List (Action w f Ω)) (α : ℝ) (b₀ : ↥F → ℝ) (T h : ℝ) :=
  (Signed.forward_waves A₁ ⁻¹' Cut.initial m.flow Ω (α*T*h)) ∩
    (m.flow.Φ (α*T*h) ∘ Signed.forward_waves A₁) ⁻¹'
      survivors dom m (T*h) A₂ (schedule F b₀ (T*h))

def OnBox (c l Q T : ℝ) (z : Plane) :=
  ∃ y, PacketCut.Box c (l*T^7) (Q*T^5) y ∧ ∃ k, z = y + WavePacket.Word.turn k

theorem selected_at [Live I B j U]
    (hw : Realizes I B K R h 0 M₁ (l*T^7/4/8) ε W A₁)
    (hf : CutTest dom m B q.levels K R h M₁ M₂ T α ε σ₁)
    (hp : ProbeTest dom B q.levels K (advancing b₀) R h M₂ M₃ T ε σ₂)
    (hg : Realizes I B K R h M₃ M₄ (T*g/4/8) ε G' A₂)
    (hc : CutTest dom m B q.levels K R h M₄ M₅ T 1 ε σ₃)
    (hmodel : (q.data e j).Two K α b₀ τ l Q g M T ε W G')
    (hk : K ⊆ q.levels) (hT : 0 < T) (hG : 0 < g)
    (hv : v ∈ K) (hd : d ∈ Ioc 0 (R/8)) (hd₁ : d ∈ Ioc 0 σ₁)
    (hd₂ : d ∈ Ioc 0 σ₂) (hd₃ : d ∈ Ioc 0 σ₃)
    (hbox : OnBox τ l Q T (position B i h v d)) :
    let x := site B i v d
    (x ∈ twoSurvivors dom m A₁ A₂ α b₀ T h ↔ (q.data e j).C i) ∧
    ((q.data e j).C i → OnBranch B q.levels i R h (delivery dom m A₁ A₂ α b₀ T h x)
      {p | |p.2-1| ≤ T*(M+g)}) := by
  obtain ⟨z,hz,k,hk'⟩ := hbox
  have h₀ := hmodel i v hv z hz k
  rw [← hk'] at h₀
  obtain ⟨h₁,p₁,hp₁,hout,hin⟩ := hw.forward hv hd (by simp) (OnBranch.site B i h (hk hv) hd) h₀
  have hcut := hf i v hv d hd₁ _ h₁ _ hp₁
  by_cases he : (q.data e j).W i
  · have hk₀ : 0 < T*g/2 := by positivity
    obtain ⟨h₂,hr⟩ := hcut.2.2 _ hk₀ _ (hin he)
    obtain ⟨p₂,hp₂,hcross⟩ := hr.point
    change PacketCut.Across (PacketCut.Probe (inputs dom B F) b₀ i v) _ _ _ _ _ at hcross
    rw [← vectors_advance] at hcross
    obtain ⟨_,h₃,hp₃⟩ := hp i v hv d hd₂ _ hcut.1 _ hp₂ _ hk₀ _ hcross
    rw [push_advance] at h₃ hp₃
    obtain ⟨p₃,hp₃',hfinal⟩ := hp₃.point
    obtain ⟨h₄,h₅⟩ := finish_second hg hc hv hd hd₃ h₃ hp₃' hfinal
    exact ⟨⟨fun h => h₄.mp h.2,fun h => ⟨h₂,h₄.mpr h⟩⟩,h₅⟩
  exact ⟨⟨fun h => False.elim (hcut.2.1 (hout he)
    (fun _ ht => subset_closure (h.1 _ ht))),fun h => False.elim (he h.1)⟩,
    fun h => False.elim (he h.1)⟩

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

variable {w : Wall L q.levels} {A₁ A₂ : List (Action w f Ω)}

def SelectedRects (B : Inlet.Band p t) (U K : Set ℝ) (C : Inlet.Fibre p t → Prop)
    (R h T τ l Q M : ℝ) (S : Set Plane) (G : Plane → Plane) :=
  ∀ i, ∀ v ∈ K, ∀ d > 0, d ≤ h → OnBox τ l Q T (position B i h v d) →
    (site B i v d ∈ S ↔ C i) ∧
    (C i → OnBranch B U i R h (G (site B i v d)) {p | |p.2-1| ≤ T*M})

theorem Window.selected_rects [Live I B j U] (q : Window B U u) (e : Persistent dom B F U)
    (a : Aligned f c θ) (band : Band f Ω E δ R) (m : Cut.OutwardLift p Y)
    (hk : K ⊆ q.levels) (hc : IsCompact K) (hY : ProfileLift p Y)
    (hα : 0 < α) (hT : 0 < T) (hg : 0 < g) (hl : 0 < l) (he : 0 < ε)
    {W G : List (Leg q.levels)}
    (hmodel : (q.data e j).Two K α b₀ τ l Q g M T ε W G) :
    ∀ᶠ h : ℝ in 𝓝[>] 0,
      let A₁ := W.map (q.run e a band h)
      let A₂ := G.map (q.run e a band h)
      SelectedRects B q.levels K (q.data e j).C R h T τ l Q (M+g)
        (twoSurvivors dom m A₁ A₂ α b₀ T h) (delivery dom m A₁ A₂ α b₀ T h) := by
  have h₀ := q.sub.trans e.inside
  obtain ⟨M₁,h₁,hw⟩ := q.realizes e a band hk hc W le_rfl
    (by positivity : 0 < l*T^7/4/8) he
  obtain ⟨M₂,h₂,σ₁,hσ₁,hf⟩ := cut_test I a band isOpen_Ioo h₀ hc hk dom hY m hT hα he M₁
  obtain ⟨M₃,h₃,σ₂,hσ₂,hp⟩ := probe_test a band isOpen_Ioo h₀ hc hk dom (advancing b₀) T he M₂
  obtain ⟨M₄,_,hv⟩ := q.realizes e a band hk hc G (h₁.trans (h₂.trans h₃))
    (by positivity : 0 < T*g/4/8) he
  obtain ⟨_,_,σ₃,hσ₃,hc'⟩ := cut_test I a band isOpen_Ioo h₀ hc hk dom hY m hT zero_lt_one he M₄
  filter_upwards [hw,hf,hp,hv,hc',Ioo_mem_nhdsGT hσ₁,Ioo_mem_nhdsGT hσ₂,
    Ioo_mem_nhdsGT hσ₃,Ioo_mem_nhdsGT (by linarith [band.positive] : 0 < R/8)]
      with h hw' hf' hp' hv' hc'' ht₁ ht₂ ht₃ ht
  dsimp only
  intro i v hv d hd hd' hbox
  exact selected_at hw' hf' hp' hv' hc'' hmodel hk hT hg hv ⟨hd,hd'.trans ht.2.le⟩
    ⟨hd,hd'.trans ht₁.2.le⟩ ⟨hd,hd'.trans ht₂.2.le⟩ ⟨hd,hd'.trans ht₃.2.le⟩ hbox

theorem on_box {A : ℝ} (hT : T ∈ Ioo (0:ℝ) 1) (hh : 0 < h)
    (hA : A ∈ Icc T (1/T)) (hs : |deriv p.u (B.a i v)| ∈ Icc l Q)
    (hphase : ∃ k : ℤ, |v/h - k*(2*Real.pi)| ≤ τ) :
    let d := T^6*h*A
    0 < d ∧ d ≤ h ∧ OnBox τ l Q T (position B i h v d) := by
  obtain ⟨k,hk⟩ := hphase
  have hp : 0 < T := hT.1
  have he : 0 < A := hp.trans_le hA.1
  have h₁ : T^6*A ≤ T^5 :=
    (mul_le_mul_of_nonneg_left hA.2 (by positivity : 0 ≤ T^6)).trans_eq (by field_simp)
  refine ⟨by positivity,?_,(v/h - k*(2*Real.pi),|deriv p.u (B.a i v)| * (T^6*A)),⟨hk,?_,?_⟩,k,?_⟩
  · rw [mul_right_comm]
    exact mul_le_of_le_one_left hh.le (h₁.trans (pow_le_one₀ hp.le hT.2.le))
  · rw [pow_succ]
    exact mul_le_mul hs.1 (mul_le_mul_of_nonneg_left hA.1 (by positivity))
      (by positivity) (abs_nonneg _)
  · exact mul_le_mul hs.2 h₁ (by positivity) ((abs_nonneg _).trans hs.2)
  · ext <;> simp [position,WavePacket.Word.turn]
    field_simp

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

theorem projected_at {S : Set Plane} {G : Plane → Plane} {C₀ : Inlet.Fibre p t → Prop}
    {P : Projection (I.wall a B isOpen_Ioo (q.sub.trans e.inside)) z f R}
    (band : Band f Ω E δ R) (hz : (I.wall a B isOpen_Ioo
      (q.sub.trans e.inside)).Matches z K) (hk : K ⊆ q.levels)
    (ha : Anchor P i v d h N) (hh : 0 < h) (hT : 0 < T)
    (hM : 0 ≤ M) (hl : 0 < l) (hd : l ≤ |deriv p.u (B.a i v)|)
    (hv : v ∈ K) (hpt : f.point s = f.point (Aligned.branch θ B i v))
    (hn : f.n s = f.n (Aligned.branch θ B i v))
    (hs : site B i v d ∈ S ↔ C₀ i)
    (hs' : C₀ i → OnBranch B q.levels i R h (G (site B i v d)) {p | |p.2-1| ≤ T*M})
    (hg : site B i v d ∈ S → dist (G (site B i v d)) (site B i v d) ≤ N*h)
    (hy : site B i v d ∈ S → |P.depth (G (site B i v d)) -
      (-dot (G (site B i v d)-f.point s) (f.n s))*z.ρ (Aligned.branch θ B i v)| ≤ T*h)
    (he : C₀ i → |μ-1/(|deriv p.u (B.a i v)|)| ≤ T)
    (he' : ¬ C₀ i → |μ| ≤ T) :
    |Calibration.projected f S G s d - h*μ| ≤ ((M+1)/l+1)*T*h := by
  have hd₀ := q.sub.trans e.inside
  have hx : f.chart s d = site B i v d := by
    rw [Frame.chart,hpt,hn,← Frame.chart,a.site B i (hd₀ (hk hv))]
  rw [Calibration.projected,Calibration.pull,hx]
  by_cases hi : C₀ i
  · have hx' := hs.mpr hi
    rw [Set.indicator_of_mem hx',Function.comp_apply]
    have h₀ := hy hx'
    have hp := a.speed B isOpen_Ioo hd₀ i (hk hv)
    rw [hz _ (hp.symm ▸ hv),signed_derivative I a B isOpen_Ioo hd₀ i (hk hv)] at h₀
    have hy' := hs' hi
    have hl' := (ha.chart _ (hy'.region a band hd₀).1 (hg hx') _).mp hy'
    exact height_arithmetic hl hd hh hT hM h₀ (P.scaled_depth hh _) hl' (he hi)
  rw [Set.indicator_of_notMem (mt hs.mp hi),zero_sub,abs_neg,abs_mul,abs_of_pos hh]
  refine (mul_le_mul_of_nonneg_left (he' hi) hh.le).trans ?_
  rw [mul_comm h T,mul_assoc]
  exact le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_left (by positivity))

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

variable {S : Set Plane} {G₀ : Plane → Plane} {C₀ : Inlet.Fibre p t → Prop}

/-- Support and label conditions of the calibration windows.
The value μ may be frozen at the cell centre. -/
def Labels (f : Frame L) (θ : ℝ) (B : Inlet.Band p t) (K : Set ℝ)
    (C₀ : Inlet.Fibre p t → Prop) (τ T h : ℝ) {ι : Type}
    (g : ι → ℝ → ℝ) (μ : ℝ → ℝ) :=
  ∀ s j, g j s ≠ 0 → ∃ i, ∃ v ∈ K,
    f.point s = f.point (Aligned.branch θ B i v) ∧
    f.n s = f.n (Aligned.branch θ B i v) ∧
    (∃ k : ℤ, |v/h - k*(2*Real.pi)| ≤ τ) ∧
    (C₀ i → |μ s - 1 / (|deriv p.u (B.a i v)|)| ≤ T) ∧
    (¬ C₀ i → |μ s| ≤ T)

theorem Window.selection (q : Window B U u) (e : Persistent dom B F U)
    (a : Aligned f c θ) (band : Band f Ω E δ R)
    (hk : K ⊆ q.levels) (hc : IsCompact K) (hT : T ∈ Ioo (0:ℝ) 1)
    (hl : 0 < l) (hM : 0 ≤ M) (hN : ((M+1)/l+1) ≤ N)
    (hb : ∀ i, ∀ v ∈ K, |deriv p.u (B.a i v)| ∈ Icc l Q) (τ : ℝ) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ {S : Set Plane} {G : Plane → Plane}
      {C₀ : Inlet.Fibre p t → Prop} {ι : Type} {g : ι → ℝ → ℝ} {μ : ℝ → ℝ},
      Calibration.Moves (closure Ω) S G h N →
      SelectedRects B q.levels K C₀ R h T τ l Q M S G →
      Labels f θ B K C₀ τ T h g μ →
      (∀ s, |μ s| ≤ N) → (∀ s, |f.k s| ≤ N) →
      Calibration.Selection f (closure Ω) S G T h (T^6*h) N g μ := by
  have h₀ := q.sub.trans e.inside
  have hN' : 0 ≤ N := le_trans (by positivity) hN
  obtain ⟨z,P,hz,hP⟩ := anchors a band isOpen_Ioo h₀ hc hk N
  filter_upwards [hP,P.linear_depth band (show 0 ≤ N*2 by positivity) hT.1,
    eventually_small,Ioo_mem_nhdsGT (by linarith [band.positive] : 0 < R/8)]
      with h ha he hh hr
  intro S G C₀ ι g μ hm hrect hlabel hμ hcurv
  refine ⟨hm,hμ,hcurv,?_⟩
  intro s j hj A hA
  obtain ⟨i,v,hv,hpt,hn,hphase,h₁,h₂⟩ := hlabel s j hj
  obtain ⟨hd,hd',hbox⟩ := on_box hT hh.1 hA (hb i v hv) hphase
  obtain ⟨hs,hs'⟩ := hrect i _ hv _ hd hd' hbox
  refine le_trans (projected_at (e := e) band hz hk (ha i v hv _
    ⟨hd,hd'.trans hr.2.le⟩) hh.1 hT.1 hM hl (hb i v hv).1 hv hpt hn hs hs'
    (fun hx => by rw [dist_eq_norm]; exact hm.bound _ hx) ?_ h₁ h₂) ?_
  · intro hx
    have hi : f.point (Aligned.branch θ B i v) ∈ closure Ω := by
      have hv' := Ioo_subset_Icc_self (Aligned.interior B i (h₀ (hk hv)))
      rw [Aligned.branch,a.point _ hv']
      exact (c.frontier_mem dom (Or.inl hv')).1
    have hm' : G (site B i v (T^6*h*A)) ∈ closure Ω := interior_subset (hm.stays hx)
    rw [hpt,hn]
    apply he _ hi _ hm'
    rw [← a.site B i (h₀ (hk hv))] at hx ⊢
    refine (hm.distance hd.le hx).trans ?_
    rw [mul_assoc N 2]
    exact mul_le_mul_of_nonneg_left (show h + T^6*h*A ≤ 2*h by linarith) hN'
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hN hT.1.le) hh.1.le

end

end SingleControl.SignedRealization
