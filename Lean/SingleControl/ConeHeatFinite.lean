module
public import SingleControl.ConeHeatProgram

/-! # Reduction of general cone corrections to finite continuous programs -/

@[expose] public noncomputable section
namespace SingleControl.Cone.Passive
open Set LocalizedBoundary LocalizedBoundary.Spatial MeasureTheory Filter Topology
open scoped InnerProductSpace ContDiff
open Planar.ArcControl SingleControl.Pulse SingleControl.Cone.Rough
open SingleControl.Reset (Drive Gap)
set_option maxHeartbeats 1300000
variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p : Densities c}
  {φ α : ℝ → ℝ} {h : Domain Ω Γ} {Y : H Ω} {T a d η ε b : ℝ}
  {K L : Type} [TopologicalSpace K] [TopologicalSpace L] {A : L → ℝ → ℝ}
  {I J : Set ℝ}

variable {x y : ℝ}

variable {m : ℕ} {P : Program L m} {e : Fin m → Rough.BoundaryData c}


def FiniteRealization (h : Domain Ω Γ) (p : Densities c) (Y : H Ω) (φ : ℝ → ℝ) : Prop :=
  ∀ {T η ε x y b : ℝ}, 0 < x → x < y → y < b → b < T → 0 < η → 0 < ε →
  ∀ {K L : Type} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    [TopologicalSpace L] [CompactSpace L] [T2Space L],
    ∀ (X₀ : C(K,X Ω)) (F : C(K,Drive Ω T)) {I : Set ℝ} {A : L → ℝ → ℝ},
    Background T T I A → (∀ k t, b ≤ t → A k t = 0) →
    ∀ (G D : C(L,Signals c T)), (∀ k, JointTrace c φ (A k) (G k)) →
    ∀ (m : ℕ) (P : Program L m) (e : Fin m → Rough.BoundaryData c),
    (∀ j, Generated p φ P.base j (e j)) →
    (∀ j, Continuous (fun z : L × ℝ => P.g z.1 j z.2)) →
    (∀ k, ActiveSum (P.data k) x y e (D k)) →
    ∃ B, JointWall.Realizes h Y φ (starts X₀) F A (G + D) B η ε

theorem idle_sum {g g' : Signals c T} (hg : JointTrace c φ α g)
    (hoff : ∀ t, b ≤ t → α t = 0) (hb : 0 ≤ b)
    (hz : ∀ᵐ t ∂time T, b ≤ t → g' t = 0) : JointWall.Idle b α (g+g') := by
  have hs : Icc b T ⊆ Icc 0 T := Icc_subset_Icc_left hb
  filter_upwards [JointWall.idle_trace hb hg hoff,
    ae_restrict_of_ae_restrict_of_subset hs hz,
    ae_restrict_of_ae_restrict_of_subset hs (Lp.coeFn_add g g'),
    ae_restrict_mem measurableSet_Icc] with t ht hv he hm
  exact ⟨ht.1,he.trans (by rw [Pi.add_apply,ht.2,hv hm.1,add_zero])⟩

theorem idle_program {g g' : Signals c T} {d : ListData m}
    (hg : JointTrace c φ α g) (hoff : ∀ t, b ≤ t → α t = 0) (hb : 0 ≤ b)
    (hy : y < b) (hs : ActiveSum d x y e g') : JointWall.Idle b α (g+g') := by
  apply idle_sum hg hoff hb
  filter_upwards [hs] with t ht
  intro hi
  exact ht.trans (indicator_of_notMem (fun hu => (hy.trans_le hi).not_ge hu.2) _)


theorem FiniteRealization.regular (hr : FiniteRealization h p Y φ)
    (hY : ProfileLift p Y) : RegularRealization h p Y φ := by
  intro T η ε hT hη hε K L _ _ _ _ _ _ X₀ F I J A hA G D hG hD hc hi hoff
  have hj := hA.inner
  rw [sub_self] at hj
  obtain ⟨x,y,hx,hy,ht,hxy⟩ := compact_window hT (hA.compact.union hc) (union_subset hj hi)
  obtain ⟨b,hb,hbt⟩ := exists_between ht
  have hb' := ((hx.trans hy).trans hb).le
  have h₀ (k) (t : ℝ) (ht : b ≤ t) : A k t = 0 :=
    Function.notMem_support.mp fun hn =>
      ((hxy (Or.inl (hA.common k (subset_tsupport _ hn)))).2.trans hb).not_ge ht
  have hd (k) : ∀ᵐ t ∂time T, t ∉ Ioc x y → D k t = 0 := by
    filter_upwards [hoff k] with t hh
    exact fun ho => hh fun hz => ho (Ioo_subset_Ioc_self (hxy (Or.inr hz)))
  have hid (k) : JointWall.Idle b (A k) (G k+D k) := by
    apply idle_sum (hG k) (h₀ k) hb'
    filter_upwards [hd k] with t ht
    exact fun hh => ht fun hz => (hb.trans_le hh).not_ge hz.2
  have hjoint : Continuous (fun z : L × ℝ => A z.1 z.2) := by
    simpa only [iteratedDeriv_zero] using hA.joint 0
  have hc' : Continuous (fun z : (K × L) × ℝ => A z.1.2 z.2) :=
    hjoint.comp (continuous_fst.snd.prodMk continuous_snd)
  obtain ⟨r,hr',hu⟩ := read_tolerance (A := fun i : K × L => A i.2) h hY hc'
    ⟨fun z => starts X₀ z.1,(starts X₀).continuous.comp continuous_fst⟩
    ⟨fun z => F z.1,F.continuous.comp continuous_fst⟩
    ⟨fun z => (G+D) z.2,(G+D).continuous.comp continuous_snd⟩
    hb' hbt (fun z => hid z.2) (half_pos hε)
  obtain ⟨m,P,e,V,he,hj',ha,hv⟩ := active_program D hD hd hr'
  obtain ⟨B,hB,h₁,h₂,h₃⟩ := hr hx hy hb hbt hη (half_pos hε) X₀ F hA h₀ G V hG m P e he hj' ha
  refine ⟨B,hB,h₁,h₂,?_⟩
  intro k j g hg z q hz hq
  have hi := idle_program (hG j) (h₀ j) hb' hb (ha j)
  obtain ⟨C,⟨l⟩⟩ := h.velocity_interpolation
  obtain ⟨M,hM,hm⟩ := hY.velocity h (hA.valid j).smooth.continuous T
  obtain ⟨v,W,hw⟩ := solve h one_pos hT l (starts X₀ k).property hm hM (F k)
    (wallSignal_trace h (G j+V j))
  obtain ⟨S,hS⟩ := Reset.shifted_continuous h one_pos (sub_pos.mpr hbt) hb' le_rfl
    (show b + (0+(T-b)) ≤ T by rw [zero_add,add_sub_cancel])
  let u : Solenoidal Ω := ⟨W b,JointWall.tangent hw ⟨hb',hbt.le⟩⟩
  have hq' := hS (u,F k)
  simp only [zero_add] at hq'
  have hread : JointWall.Reads h Y (starts X₀ k) (F k) (A j) (G j+V j) (S (u,F k)) :=
    ⟨C,l,v,W,hw,JointWall.read_tail hw hb' hbt hi (x := u) rfl hq'⟩
  have h₄ := h₃ k j g hg z _ hz hread
  have h₅ := hu (k,j) (G j+V j) hi
    (show ‖(G j+V j)-(G j+D j)‖ < r by rw [add_sub_add_left_eq_sub]; exact hv j) _ q hread hq
  have htri := dist_triangle z (S (u,F k)) q
  simp only [dist_eq_norm] at htri
  exact htri.trans_lt ((add_lt_add h₄ h₅).trans_eq (add_halves ε))

theorem FiniteRealization.realization (hr : FiniteRealization h p Y φ)
    (hY : ProfileLift p Y) : JointWall.ConeRealization h p Y φ :=
  RegularRealization.realization (hr.regular hY) hY

end SingleControl.Cone.Passive
