module

public import Planar.WallEvolution.Approximate

/-! # A single-valued linear graph on the full velocity space -/

@[expose] public noncomputable section
namespace Planar.Interior.WallEvolution
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane}
set_option maxHeartbeats 250000

open Passage

variable {dom : Domain Ω Γ} {Y P Q : Motion Ω} {s S t a ε δ : ℝ} {v z : X Ω}
variable {w u : X Ω}

theorem exists_response (hp : Rich dom Y S) (hs : s ∈ Icc (0:ℝ) S) (v : X Ω) :
    ∃ z, Response dom Y s S v z := by
  choose P hP hi using fun n => forward hp hs (curl Ω v) (radius_pos n)
  obtain ⟨q,hq⟩ := cauchySeq_tendsto_of_complete (cauchy hs hP hi)
  refine ⟨reconstruction dom.curl_bijective q,?_⟩
  intro ε he
  obtain ⟨n,hn,hn'⟩ := ((radius_limit.eventually (gt_mem_nhds he)).and
    (Metric.tendsto_nhds.mp hq ε he)).exists
  refine ⟨P n,fun t ht => ⟨(hP n t ht).1, (hP n t ht).2.trans hn⟩,(hi n).trans hn.le,?_⟩
  rw [curl_reconstruction]
  exact hn'.le

theorem seq_response (h : Response dom Y s S v z) :
    ∃ P : ℕ → Motion Ω, (∀ n, Approx dom Y s S (P n) (radius n)) ∧
      Tendsto (fun n => ((P n).q s).1) atTop (𝓝 (curl Ω v)) ∧
      Tendsto (fun n => ((P n).q S).1) atTop (𝓝 (curl Ω z)) := by
  choose P hP hi he using fun n => h _ (radius_pos n)
  exact ⟨P,hP,tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) hi radius_limit),
    tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) he radius_limit)⟩

theorem stability (h : Response dom Y s S v z) (h' : Response dom Y s S w u)
    (ha : BoundedBy Y 0 S a) (hs : s ∈ Icc (0:ℝ) S) :
    dist (curl Ω z) (curl Ω u) ^ 2 ≤ Real.exp (a * (S-s)) *
      (dist (curl Ω v) (curl Ω w) ^ 2) := by
  obtain ⟨P,hP,hi,he⟩ := seq_response h
  obtain ⟨Q,hQ,hi',he'⟩ := seq_response h'
  have hh := (((hi.dist hi').pow 2).add ((radius_limit.add radius_limit).pow 2)).const_mul
    (Real.exp (a*(S-s)))
  simpa using
    le_of_tendsto_of_tendsto' ((he.dist he').pow 2) hh (fun n => estimate (hP n) (hQ n) ha hs)

theorem unique (hs : s ∈ Icc (0:ℝ) S) (h : Response dom Y s S v z)
    (h' : Response dom Y s S v u) : z = u := by
  obtain ⟨a,_,ha⟩ := exists_bound Y 0 S
  have hh := stability h h' ha hs
  rw [dist_self,zero_pow (by decide),mul_zero] at hh
  exact dom.curl_bijective.1 (dist_eq_zero.mp (by nlinarith only [hh]))

theorem subtract (h : Response dom Y s S v z) (h' : Response dom Y s S w u) :
    Response dom Y s S (v-w) (z-u) := by
  intro ε he
  obtain ⟨P,hP,hi,hf⟩ := h (ε/2) (half_pos he)
  obtain ⟨Q,hQ,hi',hf'⟩ := h' (ε/2) (half_pos he)
  have ha := Approx.sub (show Approx dom Y s S P (ε/2) from hP)
    (show Approx dom Y s S Q (ε/2) from hQ)
  rw [add_halves] at ha
  refine ⟨_,ha,?_,?_⟩
  · rw [map_sub]
    exact (dist_sub_sub_le _ _ _ _).trans ((add_le_add hi hi').trans_eq (add_halves _))
  · rw [map_sub]
    exact (dist_sub_sub_le _ _ _ _).trans ((add_le_add hf hf').trans_eq (add_halves _))

def scaled (c : ℝ) (P : Motion Ω) : Motion Ω where
  q t := c • P.q t
  r t := c • P.r t
  cont := (continuous_const (y := c)).smul P.cont
  slope := (continuous_const (y := c)).smul P.slope
  deriv t := (P.deriv t).const_smul c

theorem multiply (h : Response dom Y s S v z) (c : ℝ) :
    Response dom Y s S (c • v) (c • z) := by
  intro ε he
  have hc : 0 < ‖c‖ + 1 := by positivity
  let δ := ε/(‖c‖+1)
  have hd : 0 < δ := div_pos he hc
  obtain ⟨P,hP,hi,hf⟩ := h δ hd
  have hsmall {x : ℝ} (hx : x ≤ δ) : ‖c‖*x < ε :=
    (mul_le_mul_of_nonneg_left hx (norm_nonneg _)).trans_lt
      ((mul_lt_mul_of_pos_right (lt_add_one _) hd).trans_eq (mul_div_cancel₀ _ hc.ne'))
  refine ⟨scaled c P,?_,?_,?_⟩
  · intro t ht
    refine ⟨(valid dom).smul_mem c (hP t ht).1,?_⟩
    have eq : defect 0 (Y.q t) ((scaled c P).q t) ((scaled c P).r t) =
        c • defect 0 (Y.q t) (P.q t) (P.r t) := by
      simp only [scaled,defect,linearized,Prod.smul_fst,Prod.smul_snd,map_smul,
        smul_apply,zero_smul,smul_add,smul_sub,smul_zero]
    rw [eq,norm_smul]
    exact hsmall (hP _ ht).2.le
  · rw [map_smul]
    simp only [scaled,Prod.smul_fst]
    rw [dist_eq_norm,← smul_sub,norm_smul,← dist_eq_norm]
    exact (hsmall hi).le
  · rw [map_smul]
    simp only [scaled,Prod.smul_fst]
    rw [dist_eq_norm,← smul_sub,norm_smul,← dist_eq_norm]
    exact (hsmall hf).le

end Planar.Interior.WallEvolution
