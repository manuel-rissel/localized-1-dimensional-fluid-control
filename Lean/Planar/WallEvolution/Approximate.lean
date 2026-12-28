module

public import Planar.WallEvolution.Estimate

/-! # Existence by time reversal and convergence in vorticity -/

@[expose] public noncomputable section
namespace Planar.Interior.WallEvolution
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane}
set_option maxHeartbeats 1500000

open Passage

variable {dom : Domain Ω Γ} {Y P Q : Motion Ω} {s S t a ε δ : ℝ} {v z : X Ω}

def turnTime (P : Motion Ω) (S : ℝ) : Motion Ω where
  q t := P.q (S-t)
  r t := -P.r (S-t)
  cont := P.cont.comp (continuous_const.sub continuous_id)
  slope := (P.slope.comp (continuous_const.sub continuous_id)).neg
  deriv t := by
    have h := (P.deriv (S-t)).scomp t ((hasDerivAt_id' t).const_sub S)
    rw [neg_one_smul] at h
    exact h

theorem rich_backward (h : Rich dom Y S) (hs : s ∈ Icc (0:ℝ) S) :
    Rich dom (Y.backward S) (S-s) := by
  have hi {u : ℝ} (hu : u ∈ Icc 0 (S-s)) : S-u ∈ Icc (0:ℝ) S :=
    reflect_time (Icc_subset_Icc_right (sub_le_self S hs.1) hu)
  intro u hu
  apply Dense.mono _ (h _ (hi hu))
  rintro _ ⟨P,rfl⟩
  refine ⟨⟨turnTime P.val S,?_⟩,rfl⟩
  intro t ht
  obtain ⟨hv,he⟩ := P.property _ (hi ht)
  refine ⟨hv,?_⟩
  change -P.val.r (S-t) = -(P.val.q (S-t)).2.2.1 (-(Y.q (S-t)).1)
  rw [he,map_neg]

def atUnit (P : Curve Ω Unit) : Motion Ω where
  q t := P.q (t,())
  r t := P.r (t,())
  cont := P.cont.comp (continuous_id.prodMk continuous_const)
  slope := P.slope.comp (continuous_id.prodMk continuous_const)
  deriv t := P.deriv t ()

/-- Time reversal of the terminal-value construction supplies accurate
solutions with any prescribed initial vorticity. -/
theorem forward (h : Rich dom Y S) (hs : s ∈ Icc (0:ℝ) S)
    (x : Scalar Ω) (he : 0 < ε) :
    ∃ P : Motion Ω, Approx dom Y s S P ε ∧ dist (P.q s).1 x ≤ ε := by
  obtain ⟨Q,hq,hi⟩ := (rich_backward h hs).approximate (sub_nonneg.mpr hs.2)
    0 (continuous_const (X := Unit) (y := x)) he he
  refine ⟨turnTime (atUnit Q) S,?_,hi ()⟩
  intro t ht
  have hu : S-t ∈ Icc 0 (S-s) := ⟨sub_nonneg.mpr ht.2,sub_le_sub_left ht.1 _⟩
  obtain ⟨hv,hd⟩ := hq _ hu ()
  refine ⟨hv,?_⟩
  change ‖defect 0 (-Y.q (S-(S-t))) (Q.q (S-t,())) (Q.r (S-t,()))‖ < ε at hd
  rw [sub_sub_cancel,← neg_neg (Q.r (S-t,())),defect_neg,norm_neg] at hd
  exact hd

def radius (n : ℕ) : ℝ := 1/((n:ℝ)+1)

theorem radius_pos (n : ℕ) : 0 < radius n := by unfold radius; positivity

theorem radius_limit : Tendsto radius atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

theorem tendsto_pair {f : ℕ → ℝ} (hf : Tendsto f atTop (𝓝 0)) :
    Tendsto (fun p : ℕ × ℕ => f p.1 + f p.2) atTop (𝓝 0) := by
  have h₁ : Tendsto (@Prod.fst ℕ ℕ) atTop atTop :=
    tendsto_atTop.2 fun n => (eventually_ge_atTop (n,n)).mono fun _ h => h.1
  have h₂ : Tendsto (@Prod.snd ℕ ℕ) atTop atTop :=
    tendsto_atTop.2 fun n => (eventually_ge_atTop (n,n)).mono fun _ h => h.2
  simpa only [Function.comp_def,zero_add] using (hf.comp h₁).add (hf.comp h₂)

theorem cauchy (hs : s ∈ Icc (0:ℝ) S) {P : ℕ → Motion Ω}
    (hP : ∀ n, Approx dom Y s S (P n) (radius n))
    {x : Scalar Ω} (hi : ∀ n, dist ((P n).q s).1 x ≤ radius n) :
    CauchySeq (fun n => ((P n).q S).1) := by
  obtain ⟨a,_,ha⟩ := exists_bound Y 0 S
  let M := Real.exp (a*(S-s))
  rw [cauchySeq_iff_tendsto_dist_atTop_0]
  have he (p : ℕ × ℕ) : dist ((P p.1).q S).1 ((P p.2).q S).1 ≤
      Real.sqrt (M * ((radius p.1 + radius p.2)^2 + (radius p.1 + radius p.2)^2)) := by
    have h₀ : dist ((P p.1).q s).1 ((P p.2).q s).1 ≤ radius p.1 + radius p.2 :=
      (dist_triangle_right _ _ x).trans (add_le_add (hi _) (hi _))
    apply Real.le_sqrt_of_sq_le
    exact (estimate (hP p.1) (hP p.2) ha hs).trans
      (mul_le_mul_of_nonneg_left (add_le_add_left (pow_le_pow_left₀ dist_nonneg h₀ 2) _)
        (Real.exp_pos _).le)
  apply squeeze_zero (fun _ => dist_nonneg) he
  have hh := (tendsto_pair radius_limit).pow 2
  simpa using ((hh.add hh).const_mul M).sqrt

end Planar.Interior.WallEvolution
