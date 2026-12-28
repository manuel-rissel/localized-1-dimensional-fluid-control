module
public import SingleControl.ClearanceBridgeVaryMargins
public import SingleControl.ClearanceBridgeVaryEvolution

/-! # Simultaneous effective traces on both legs of a cycle -/

@[expose] public noncomputable section
namespace SingleControl.ClearanceBridge.Vary
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff Topology InnerProductSpace

open SingleControl.Reversal SingleControl.Cone.Transition

open Planar.ArcControl SingleControl.Reset SingleControl.JointWall
open SingleControl.Cone.Rough SingleControl.Wall

variable {Ω Γ : Set Plane} {dom : Domain Ω Γ} {c : Arcs Ω Γ} {p : Densities c}
  {Y : H Ω} {φ α β : ℝ → ℝ} {T a b d e σ w η ε : ℝ} {A : Type} [TopologicalSpace A]
  {K : Type} [TopologicalSpace K] [CompactSpace K] [T2Space K]
  {X Z : C(K,Scalar Ω)} {F : C(K,Drive Ω T)}

variable [CompactSpace A] [T2Space A] {q : ℝ → ℝ} {J : Set ℝ} {B : A → ℝ → ℝ}
  {g : C(A,Signals c d)}

theorem push_trace (h : ConeRealization dom p Y φ) (hφ : Inlet.Trace c φ)
    (hq : Signed.Positive p φ q ∨ JointWall.Available dom c Y φ q)
    (hd : 0 < d) (hη : 0 < η) (he : 0 < ε) (X : C(K,Solenoidal Ω)) (f : C(K,Drive Ω d))
    (hB : Cone.Background d d J B) (hn : ∀ i t, 0 ≤ B i t)
    (hg : ∀ i, JointTrace c (φ+q) (B i) (g i)) :
    ∃ C, JointWall.Realizes dom Y φ X f B g C η ε := by
  rcases hq with hq|hq
  case inr =>
    apply hq d η ε hd hη he K A X f B B J J hB hB g
    intro i
    filter_upwards [hg i] with t ht
    filter_upwards [ht] with y hy
    simpa only [Pi.add_apply,mul_add] using hy
  obtain ⟨G,hG⟩ := traces (A := B) hφ (by simpa using hB.joint 0) d
  have hoff : ∀ i, ∀ᵐ t ∂time d, t ∉ J → (g-G) i t = 0 := by
    intro i
    change ∀ᵐ t ∂time d, t ∉ J → (g i-G i) t = 0
    filter_upwards [hg i,hG i,Lp.coeFn_sub (g i) (G i)] with t ht ht' ht'' hn'
    have ha : B i t = 0 := image_eq_zero_of_notMem_tsupport (fun h => hn' (hB.common i h))
    rw [ht'',Pi.sub_apply,trace_zero ht ha,trace_zero ht' ha,sub_zero]
  have hc : ∀ i, ∀ᵐ t ∂time d, (g-G) i t ∈ (Cone.Inlet.directions p φ).carrier := by
    rintro i
    obtain ⟨H,hm,hp,hh⟩ := hq
    change ∀ᵐ t ∂time d, (g i-G i) t ∈ _
    filter_upwards [hg i,hG i,Lp.coeFn_sub (g i) (G i)] with t ht ht' ht''
    rw [ht'',Pi.sub_apply]
    refine (Cone.Inlet.mem p hφ _).mpr
      ⟨fun r => B i t * H r,measurable_const.mul hm,fun r => mul_nonneg (hn _ _) (hp _),?_⟩
    filter_upwards [ht,ht',Lp.coeFn_sub (g i t) (G i t)] with y hy hy' hy''
    rw [hy'',Pi.sub_apply,hy,hy',Pi.add_apply,hh]
    ring
  have hr := h hd hη he X f hB G (g-G) hG hc hB.compact
    (by simpa only [sub_self] using hB.inner) hoff
  rwa [add_sub_cancel] at hr

theorem pull_trace (h : ConeRealization dom p Y φ) (hφ : Inlet.Trace c φ)
    (hd : 0 < d) (hη : 0 < η) (he : 0 < ε)
    (X : C(K,Solenoidal Ω)) (f : C(K,Drive Ω d))
    (hB : Cone.Background d d J B) (hn : ∀ i t, B i t ≤ 0) :
    ∃ C, JointWall.Realizes dom Y φ X f B (0 : C(A,Signals c d)) C η ε := by
  obtain ⟨G,hG⟩ := traces (A := B) hφ (by simpa using hB.joint 0) d
  have hoff : ∀ i, ∀ᵐ t ∂time d, t ∉ J → (-G) i t = 0 := by
    intro i
    change ∀ᵐ t ∂time d, t ∉ J → (-(G i)) t = 0
    filter_upwards [hG i,Lp.coeFn_neg (G i)] with t ht ht' hn'
    have ha : B i t = 0 := image_eq_zero_of_notMem_tsupport (fun h => hn' (hB.common i h))
    rw [ht',Pi.neg_apply,trace_zero ht ha,neg_zero]
  have hr := h hd hη he X f hB G (-G) hG (fun i => cancel_trace hφ (hG i) (hn i) p)
    hB.compact (by simpa only [sub_self] using hB.inner) hoff
  rwa [add_neg_cancel] at hr

end SingleControl.ClearanceBridge.Vary
