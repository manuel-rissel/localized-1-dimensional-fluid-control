module
public import SingleControl.JointExtensionFinite

/-! # Single directions and conversion to the original velocity norm -/

@[expose] public noncomputable section
namespace SingleControl.Reflection.Joint
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar.ArcControl SingleControl.Cone.Rough SingleControl.JointWall SingleControl.Reset
open scoped Topology ContDiff InnerProductSpace

variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p : Densities c}
    {dom : Domain Ω Γ} {Y : H Ω} {φ : ℝ → ℝ}
    {K L : Type} [TopologicalSpace K] [TopologicalSpace L]
    {T a b η ε : ℝ} {A : L → ℝ → ℝ} {I J : Set ℝ} {G : C(L,Signals c T)}
    {n : ℕ} {S : Finset (Fin n)} {P : Fin n → BoundaryData c} {D : Fin n → L → ℝ → ℝ}
    {w : BoundaryData c}


theorem ListSignal.raw (hg : ListSignal w A S P D G)
    {p₀ : Fin n → ℝ → ℝ} (hw : ⇑w =ᵐ[Cone.Inlet.ds c] φ)
    (hp : ∀ j, ⇑(P j) =ᵐ[Cone.Inlet.ds c] p₀ j) (y : L) :
    ∀ᵐ t ∂time T, ⇑(G y t) =ᵐ[Cone.Inlet.ds c]
      fun x => A y t * φ x + ∑ j ∈ S, D j y t * p₀ j x := by
  filter_upwards [hg y] with t ht
  rw [ht]
  clear hg ht
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty,add_zero]
    filter_upwards [Lp.coeFn_smul (A y t) w,hw] with x hx hy
    rw [hx,Pi.smul_apply,hy,smul_eq_mul]
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj,← add_assoc,add_right_comm]
    filter_upwards [ih,Lp.coeFn_add (A y t • w + ∑ k ∈ s, D k y t • P k) (D j y t • P j),
      Lp.coeFn_smul (D j y t) (P j),hp j] with x hx he hs hj'
    simp only [he,Pi.add_apply,hx,hs,Pi.smul_apply,hj',smul_eq_mul,Finset.sum_insert hj]
    ring

theorem single {j : Fin n} {q : ℝ → ℝ}
    (hw : ⇑w =ᵐ[Cone.Inlet.ds c] φ) (hp : ⇑(P j) =ᵐ[Cone.Inlet.ds c] q)
    (hq : Available dom c Y φ q) : Attains dom Y φ w P {j} := by
  intro T η ε ht hη hε K L _ _ _ _ _ _ X f A D I ha hd G hg
  apply hq T η ε ht hη hε K L X f A (D j) I I ha (hd j) G
  intro y
  filter_upwards [hg y] with t h
  rw [h,Finset.sum_singleton]
  filter_upwards [Lp.coeFn_add (A y t • w) (D j y t • P j),Lp.coeFn_smul (A y t) w,
    Lp.coeFn_smul (D j y t) (P j),hw,hp] with x hx h₁ h₂ h₃ h₄
  simp only [hx,Pi.add_apply,h₁,h₂,Pi.smul_apply,h₃,h₄,smul_eq_mul]

theorem empty (hY : ProfileLift p Y) (hw : ⇑w =ᵐ[Cone.Inlet.ds c] φ) :
    Attains dom Y φ w P ∅ := by
  intro T η ε ht hη hε K L _ _ _ _ _ _ X f A D I ha hd G hg
  refine ⟨A,⟨_,ha⟩,fun _ => rfl,fun _ _ => by simpa using hη,?_⟩
  intro k y g h z q hz hq
  have hG : JointTrace c φ (A y) (G y) := by
    filter_upwards [hg y] with t ht'
    rw [ht',Finset.sum_empty,add_zero]
    filter_upwards [Lp.coeFn_smul (A y t) w,hw] with x hx he
    rw [hx,Pi.smul_apply,he,smul_eq_mul]
  rw [same_trace h hG] at hz
  rw [hz.unique hq hY (ha.valid y).smooth.continuous ht.le,sub_self,norm_zero]
  exact hε


theorem ListSignal.response [CompactSpace K] [CompactSpace L]
    (hg : ListSignal w A S P D G) (dom : Domain Ω Γ) (hY : ProfileLift p Y)
    (ht : 0 < T) (ha : Cone.Background T T I A) (hd : ∀ j, Cone.Background T T I (D j))
    (X : C(K,Solenoidal Ω)) (f : C(K,Drive Ω T)) :
    ∃ Z : C(K × L,Scalar Ω), ∀ k y, Reads dom Y (X k) (f k) (A y) (G y) (Z (k,y)) := by
  have hi := ha.inner
  rw [sub_self] at hi
  obtain ⟨a,b,ha₀,hab,hb,he⟩ := Cone.Passive.compact_window ht ha.compact hi
  have hc : Continuous (fun z : L × ℝ => A z.1 z.2) := by
    simpa only [iteratedDeriv_zero] using ha.joint 0
  obtain ⟨Z,hZ⟩ := JointWall.response (A := fun i : K × L => A i.2) dom hY
    (hc.comp (continuous_fst.snd.prodMk continuous_snd))
    ⟨fun i => X i.1,X.continuous.comp continuous_fst⟩
    ⟨fun i => f i.1,f.continuous.comp continuous_fst⟩
    ⟨fun i => G i.2,G.continuous.comp continuous_snd⟩
    (ha₀.trans hab).le hb (fun i => hg.idle ha hd (ha₀.trans hab).le he i.2)
  exact ⟨Z,fun k y => hZ (k,y)⟩

theorem to_terminal {x : Solenoidal Ω} {f : Drive Ω T} {α : ℝ → ℝ}
    {g : Signals c T} {z : Scalar Ω} (h : Reads dom Y x f α g z) :
    Terminal dom Y 1 T x f α g (reconstruction dom.curl_bijective z) := h

theorem Attains.unit (h : Attains dom Y φ w P Finset.univ)
    (hY : ProfileLift p Y) (hφ : Inlet.Trace c φ)
    {p₀ : Fin n → ℝ → ℝ} (hw : ⇑w =ᵐ[Cone.Inlet.ds c] φ)
    (hp : ∀ j, ⇑(P j) =ᵐ[Cone.Inlet.ds c] p₀ j) :
    UnitAvailableList dom c Y φ p₀ := by
  intro T η ε ht hη hε K L _ _ _ _ _ _ X f A D hA hD
  obtain ⟨I,ha,hd⟩ := common hA hD
  obtain ⟨G,hg⟩ := signals w Finset.univ P ha hd
  obtain ⟨Z,hZ⟩ := hg.response dom hY ht ha hd X f
  let R := reconstruction dom.curl_bijective
  obtain ⟨δ,hδ,hs⟩ := Metric.continuousAt_iff.mp
    (show ContinuousAt R 0 from R.continuous.continuousAt) ε hε
  obtain ⟨B,⟨J,hB⟩,he,hb,hm⟩ := h ht hη hδ X f ha hd G hg
  obtain ⟨H,hH,V,hV⟩ := coupled_response dom hY hφ ht hB X f
  refine ⟨B,⟨J,hB⟩,he,hb,?_⟩
  intro k i
  refine ⟨H i,G i,_,_,hH i,hg.raw hw hp i,to_terminal (hV k i),to_terminal (hZ k i),?_⟩
  have hd' := hm k i _ (hH i) _ _ (hV k i) (hZ k i)
  rw [← map_sub]
  simpa only [map_zero,dist_zero_right] using
    hs (show dist (V (k,i)-Z (k,i)) 0 < δ by rwa [dist_zero_right])


end SingleControl.Reflection.Joint
