module
public import SingleControl.UniformReturnCoast

/-! Uniform small steps for a comparison curve with a large leading field. -/

@[expose] public noncomputable section
namespace SingleControl.UniformReturn
open Set LocalizedBoundary LocalizedBoundary.Spatial MeasureTheory Filter
open scoped InnerProductSpace Topology
variable {Ω Γ : Set Plane} {K ν T h C : ℝ}
open Planar.Interior Passage WallEvolution
namespace Bounded
variable {a b c l L R M : ℝ} {ι : Type} [Fintype ι] {w : ι → X Ω} {u v : ℝ → ι → ℝ → ℝ}
  {dom : Domain Ω Γ}
variable {J : Type} [MetricSpace J] [CompactSpace J]
  {N A : C(J,ℝ)} {Y : Motion Ω} {Z Z' : Curve Ω J} {S s t ε δ : ℝ}
  {x y : X Ω}
variable {D : Data Ω} {B : Set (Solenoidal Ω)} {hl : 0 < l}
  {k : VelocityInterpolation Ω K}
variable {p : Curve Ω J} {j : Labels Ω l L R T J} {H₀ : ℝ}
  {U : ℝ × J → Data Ω} {P : ℝ → Data Ω}

def rate (h H₀ : ℝ) := (2*H₀ + 1)/h

def penalty (dom : Domain Ω Γ) (K l h : ℝ) (Q : Data Ω) :=
  h * (4*K^2/l * ‖state dom Q‖^2)

theorem growth_rate (hp : Dominated dom k H₀ D) (hh : 0 < h) (hl : 0 < l)
    (hn : l ≤ ν) (Q : Data Ω) (hQ : penalty dom K l h Q < 1) :
    Growth k ν (rate h H₀) (state dom (h⁻¹ • D + Q)) := by
  have he := hp.growth hh (growth_bound k hl hn (le_refl ‖state dom Q‖))
  have hm : 2 * h⁻¹ * H₀ + 4 * K^2 / l * ‖state dom Q‖^2 ≤ rate h H₀ := by
    rw [rate,le_div_iff₀' hh,mul_add,← mul_assoc,← mul_assoc, mul_comm h (2:ℝ),
      mul_assoc (2:ℝ) h,mul_inv_cancel₀ hh.ne',mul_one]
    exact add_le_add le_rfl hQ.le
  intro z
  exact (he z).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hm (sq_nonneg _)))

abbrev Samples (dom : Domain Ω Γ) (w : ι → X Ω) (hl : 0 < l) (L R T : ℝ) :=
  {D : Data Ω // D ∈ valid dom ∧ view dom D ∈ translations dom w hl L R T}

def Fits (dom : Domain Ω Γ) (K l h c : ℝ) (p : Curve Ω J) (N : C(J,ℝ))
    (U : ℝ × J → Data Ω) (D : Data Ω) (u d : ℝ) (i : J) :=
  penalty dom K l h (U (u,i) - d • D) < 1 ∧
    ‖h • (drift (N i) (p.q (u,i) - d • D) - (p.r (u,i) - D.1))‖ < c

omit [CompactSpace J] in
theorem fits_near (hU : Continuous U) (i : J)
    (h₁ : penalty dom K l h (U (s,i)) < 1)
    (h₂ : ‖h • (drift (N i) (p.q (s,i)) - (p.r (s,i) - D.1))‖ < c) :
    ∀ᶠ z : (ℝ × ℝ) × J in 𝓝 ((s,0),i), Fits dom K l h c p N U D z.1.1 z.1.2 z.2 := by
  let V := fun z : (ℝ × ℝ) × J => (z.1.1,z.2)
  let d := fun z : (ℝ × ℝ) × J => z.1.2 • D
  have hd : Continuous d := continuous_fst.snd.smul continuous_const
  have hV : Continuous V := continuous_fst.fst.prodMk continuous_snd
  have hg : Continuous (fun z => penalty dom K l h (U (V z) - d z)) := by
    unfold penalty state
    exact continuous_const.mul (continuous_const.mul
      (((reconstruction dom.curl_bijective).continuous.comp
        ((hU.comp hV).sub hd).fst).norm.pow 2))
  have hp : Continuous (fun z => drift (N z.2) (p.q (V z) - d z)) := by
    have hQ := (p.cont.comp hV).sub hd
    exact ((N.continuous.comp continuous_snd).smul hQ.snd.snd.snd).sub
      (hQ.snd.snd.fst.clm_apply hQ.fst)
  have hr := ((continuous_const (y := h)).smul
    (hp.sub ((p.slope.comp hV).sub (continuous_const (y := D.1))))).norm
  have hzero : d ((s,0),i) = 0 := by
    have h' (W : Data Ω) : (0:ℝ) • W = 0 := by
      apply Prod.ext
      · exact zero_smul ℝ W.1
      apply Prod.ext
      · exact zero_smul ℝ W.2.1
      apply Prod.ext
      · exact zero_smul ℝ W.2.2.1
      exact zero_smul ℝ W.2.2.2
    exact h' _
  have he₁ : penalty dom K l h (U (V ((s,0),i)) - d ((s,0),i)) < 1 := by
    rwa [hzero,sub_zero]
  have he₂ : ‖h • (drift (N i) (p.q (V ((s,0),i)) - d ((s,0),i)) -
      (p.r (V ((s,0),i)) - D.1))‖ < c := by
    rwa [hzero,sub_zero]
  exact (hg.continuousAt.eventually (gt_mem_nhds he₁)).and
    (hr.continuousAt.eventually (gt_mem_nhds he₂))

end Bounded
end SingleControl.UniformReturn
