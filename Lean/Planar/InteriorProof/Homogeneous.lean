module

public import Planar.InteriorProof.LinearApproximation

/-! # The homogeneous response suffices for the affine return -/

@[expose] public noncomputable section
namespace Planar.Interior.Passage
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane}
set_option maxHeartbeats 1500000

open Seed
variable {K : Type} [MetricSpace K] {s S ν : ℝ} {dom : Domain Ω Γ}
  {Y : Motion Ω} {D : Data Ω} {v z w : X Ω}

/-- Only the response to the inserted direction is needed. Both its
values at the ends of the interval may be approximated in L². -/
def Response (dom : Domain Ω Γ) (Y : Motion Ω) (s S : ℝ) (v z : X Ω) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ V : Motion Ω,
    (∀ t ∈ Icc s S, V.q t ∈ valid dom ∧ ‖defect 0 (Y.q t) (V.q t) (V.r t)‖ < ε) ∧
    dist (V.q s).1 (curl Ω v) ≤ ε ∧ dist (V.q S).1 (curl Ω z) ≤ ε

theorem exact_response (V : Motion Ω)
    (hv : ∀ t ∈ Icc s S, V.q t ∈ valid dom ∧ V.r t = -linearized (Y.q t) (V.q t))
    (h₀ : (V.q s).1 = curl Ω v) (h₁ : (V.q S).1 = curl Ω z) :
    Response dom Y s S v z := by
  intro ε hε
  refine ⟨V,?_,by rw [h₀,dist_self]; exact hε.le,by rw [h₁,dist_self]; exact hε.le⟩
  intro t ht
  refine ⟨(hv t ht).1,?_⟩
  rw [defect,zero_smul,zero_sub,(hv t ht).2,sub_self,norm_zero]
  exact hε

def scaleFamily (A : C(K,ℝ)) (V : Motion Ω) : Curve Ω K where
  q x := A x.2 • V.q x.1
  r x := A x.2 • V.r x.1
  cont := (A.continuous.comp continuous_snd).smul (V.cont.comp continuous_fst)
  slope := (A.continuous.comp continuous_snd).smul (V.slope.comp continuous_fst)
  deriv t k := (V.deriv t).const_smul (A k)

theorem defect_add_smul (ν a : ℝ) (Y Z V : Data Ω) (r v : Scalar Ω) :
    defect ν Y (Z + a • V) (r + a • v) =
      defect ν Y Z r + a • defect 0 Y V v := by
  simp only [defect,linearized,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    map_add,map_smul,add_apply,smul_apply,zero_smul,smul_sub,smul_add,smul_zero]
  abel

theorem Response.pair (hp : Rich dom Y S) (hs : s ∈ Icc 0 S)
    (hr : Response dom Y s S v z) : ApproxPair dom Y s S v z := by
  intro ν _ K _ _ A L _ δ c hδ hc
  let ε := min (δ/2) (c/2) / (‖A‖+1)
  have hε : 0 < ε := by unfold ε; positivity
  have hsmall (k : K) (x : Scalar Ω) (hx : ‖x‖ ≤ ε) :
      ‖A k • x‖ ≤ δ/2 ∧ ‖A k • x‖ ≤ c/2 := by
    rw [← le_min_iff, norm_smul]
    calc
      _ ≤ (‖A‖ + 1) * ε := mul_le_mul ((A.norm_coe_le_norm k).trans
        (le_add_of_nonneg_right zero_le_one)) hx (norm_nonneg _) (by positivity)
      _ = _ := mul_div_cancel₀ _ (by positivity)
  obtain ⟨V,hv,h₀,h₁⟩ := hr ε hε
  obtain ⟨Z,hz,hl⟩ := hp.approximate (hs.1.trans hs.2) ν
    ((curl Ω).continuous.comp L.continuous) (half_pos hδ) (half_pos hc)
  refine ⟨Z,plus Z (scaleFamily A V),?_,?_,?_,?_,?_⟩
  · exact fun t ht k => ⟨(hz t ht k).1,(hz t ht k).2.trans (half_lt_self hc)⟩
  · intro t ht k
    obtain ⟨hg,he⟩ := hz t (Icc_subset_Icc_left hs.1 ht) k
    refine ⟨(valid dom).add_mem hg ((valid dom).smul_mem _ (hv t ht).1),?_⟩
    change ‖defect ν (Y.q t) (Z.q (t,k) + A k • V.q t) (Z.r (t,k) + A k • V.r t)‖ < c
    rw [defect_add_smul]
    exact (norm_add_le _ _).trans_lt
      ((add_lt_add_of_lt_of_le he (hsmall k _ (hv t ht).2.le).2).trans_eq (add_halves _))
  · intro k
    rw [dist_comm]
    exact (hl k).trans (half_le_self hδ.le)
  · intro k
    change dist (_ + _) ((Z.q (s,k)).1 + A k • (V.q s).1) ≤ _
    rw [dist_add_left,dist_comm,dist_eq_norm,← smul_sub]
    rw [dist_eq_norm] at h₀
    exact (hsmall k _ h₀).1.trans (half_le_self hδ.le)
  · intro k
    change dist ((Z.q (S,k)).1 + A k • (V.q S).1) (_ + _) ≤ _
    refine (dist_add_add_le _ _ _ _).trans ?_
    rw [dist_eq_norm (A k • _),← smul_sub]
    rw [dist_eq_norm] at h₁
    exact (add_le_add (hl k) (hsmall k _ h₁).1).trans_eq (add_halves _)

theorem transport_return (hS : 0 < S) (hs : s ∈ Icc 0 S)
    (hD : D ∈ valid dom) (hjump : reconstruction dom.curl_bijective D.1 ∈ universal w)
    (hstart : Available dom (universal w) Y 0) (hend : Available dom (universal w) Y S)
    (hy : Euler dom Y D 0 S) (hp : Rich dom Y S)
    (hv : v ∈ universal w) (hr : Response dom Y s S v z) : z ∈ universal w :=
  transfer hS hs hD hjump hstart hend hy hv (hr.pair hp hs)

end Planar.Interior.Passage
