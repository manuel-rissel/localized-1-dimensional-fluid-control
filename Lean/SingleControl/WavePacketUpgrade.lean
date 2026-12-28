module
public import SingleControl.WavePacketTrack
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Refining the first-order step to a second-order word -/
@[expose] public noncomputable section
namespace SingleControl.WavePacket.Word
open Set Filter Metric
open scoped Topology ContDiff

variable {S : Set VF} {X : VF}

def quadVelocity (X : VF) (t : ℝ) (x : E) : E :=
  X x + t • fderiv ℝ X x (X x)

def quadDefect (X : VF) (t : ℝ) (x : E) : E :=
  quadVelocity X t x - X (quad X t x)

def quadRate (X : VF) (t : ℝ) (x : E) : E :=
  fderiv ℝ X x (X x) - fderiv ℝ X (quad X t x) (quadVelocity X t x)

theorem quad_initial (X : VF) (x : E) : quad X 0 x = x := by simp [quad]

theorem quad_derivative (X : VF) (x : E) (t : ℝ) :
    HasDerivAt (fun u => quad X u x) (quadVelocity X t x) t := by
  have ht : HasDerivAt (fun u : ℝ => u^2 / 2) t t := by
    refine (((hasDerivAt_id' t).pow 2).div_const 2).congr_deriv ?_
    norm_num
  simpa only [one_smul] using! (((hasDerivAt_id' t).smul_const (X x)).const_add x).fun_add
    (ht.smul_const (fderiv ℝ X x (X x)))

theorem quadDefect_derivative (h : ContDiff ℝ ∞ X) (x : E) (t : ℝ) :
    HasDerivAt (fun u => quadDefect X u x) (quadRate X t x) t := by
  have hv := ((hasDerivAt_id' t).smul_const (fderiv ℝ X x (X x))).const_add (X x)
  have hx := (h.differentiable (by simp) (quad X t x)).hasFDerivAt.comp_hasDerivAt t
    (quad_derivative X x t)
  simpa only [one_smul] using! hv.fun_sub hx

theorem quad_continuous (h : ContDiff ℝ ∞ X) :
    Continuous (fun p : ℝ × E => quad X p.1 p.2) := by
  have hx := h.continuous.comp (continuous_snd (X := ℝ))
  have hd := ((h.continuous_fderiv (by simp)).comp continuous_snd).clm_apply hx
  exact (continuous_snd.add (continuous_fst.smul hx)).add
    (((continuous_fst.pow 2).div_const 2).smul hd)

theorem quadRate_continuous (h : ContDiff ℝ ∞ X) :
    Continuous (fun p : ℝ × E => quadRate X p.1 p.2) := by
  have hx := h.continuous.comp (continuous_snd (X := ℝ))
  have hd := ((h.continuous_fderiv (by simp)).comp continuous_snd).clm_apply hx
  exact hd.sub (((h.continuous_fderiv (by simp)).comp (quad_continuous h)).clm_apply
    (hx.add (continuous_fst.smul hd)))

/-- Uniformity in the initial point over the entire short time interval. -/
theorem tube_small {G : ℝ × E → E} (hg : Continuous G) (h₀ : ∀ x, G (0,x) = 0)
    (R : ℝ) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ x : E, ‖x‖ ≤ R → ∀ t ∈ Icc (0:ℝ) s, ‖G (t,x)‖ ≤ δ := by
  have hi : ({0} : Set ℝ) ×ˢ closedBall (0:E) R ⊆ G ⁻¹' ball 0 δ := by
    rintro ⟨t,x⟩ ⟨ht,_⟩
    change t = 0 at ht
    subst t
    simp [h₀,hd]
  obtain ⟨V,W,hV,_,hv,hw,hj⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_closedBall _ _) (isOpen_ball.preimage hg) hi
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds (hv (mem_singleton (0:ℝ))))
  filter_upwards [Ioo_mem_nhdsGT hr] with s hs
  intro x hx t ht
  have ht' : t ∈ V := hb (by simpa [mem_ball,Real.norm_eq_abs,abs_of_nonneg ht.1]
    using (ht.2.trans_lt hs.2))
  have hx' : x ∈ W := hw (by simpa [mem_closedBall] using hx)
  have h : G (t,x) ∈ ball 0 δ := hj (show (t,x) ∈ V ×ˢ W from ⟨ht',hx'⟩)
  rw [mem_ball,dist_zero_right] at h
  exact h.le

theorem quad_near (h : ContDiff ℝ ∞ X) (R : ℝ) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ x : E, ‖x‖ ≤ R → ∀ t ∈ Icc (0:ℝ) s,
      dist (quad X t x) x ≤ δ := by
  simp only [dist_eq_norm]
  exact tube_small ((quad_continuous h).sub continuous_snd)
    (fun x => by simp [quad_initial]) R hd

/-- Along the quadratic path the velocity defect is uniformly o(s).
Its derivative vanishes initially on the whole closed ball. -/
theorem quad_defect_small (h : ContDiff ℝ ∞ X) (R : ℝ) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ x : E, ‖x‖ ≤ R → ∀ t ∈ Icc (0:ℝ) s,
      dist (quadVelocity X t x) (X (quad X t x)) ≤ δ*s := by
  have h₀ : ∀ x, quadRate X 0 x = 0 := by
    intro x
    simp [quadRate,quad_initial,quadVelocity]
  filter_upwards [tube_small (quadRate_continuous h) h₀ R hd] with s hs
  intro x hx t ht
  have hu : (0:ℝ) ∈ Icc (0:ℝ) s := ⟨le_rfl,ht.1.trans ht.2⟩
  have hb := (convex_Icc (0:ℝ) s).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun u => quadDefect X u x) (f' := fun u => quadRate X u x)
    (fun u _ => (quadDefect_derivative h x u).hasDerivWithinAt) (hs x hx) hu ht
  have he : quadDefect X 0 x = 0 := by simp [quadDefect,quadVelocity,quad_initial]
  rw [he,sub_zero,sub_zero,Real.norm_eq_abs,abs_of_nonneg ht.1] at hb
  rw [dist_eq_norm]
  exact hb.trans (mul_le_mul_of_nonneg_left ht.2 hd.le)

/-- Apply the first-order tracking word on the quadratic comparison
path with velocity tolerance proportional to the time interval. The
whole tube fits into the short-step excursion ball. -/
theorem step_second (h : ContDiff ℝ ∞ X) (hs : Step S X) : Second S X := by
  intro R hR ε hε
  obtain ⟨C,hC,htrack⟩ := step_track h hs (R+1) 1 (by linarith) zero_lt_one
  have hρ := half_pos hε
  have hm : 0 < min (ε/2) 1 := lt_min hρ zero_lt_one
  have hd := div_pos hε hC
  have hT : Tendsto (fun s : ℝ => ε*s^2) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_nhdsWithin_of_tendsto_nhds
      (tendsto_id : Tendsto (fun s : ℝ => s) (𝓝 0) (𝓝 0))).pow 2).const_mul ε
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one,quad_near h R hm,quad_defect_small h R hd,
    hT.eventually (gt_mem_nhds hm)] with s ht hn he hsmall
  have hbound : C * (ε/C*s) * s = ε*s^2 := by
    rw [← mul_assoc,mul_div_cancel₀ _ hC.ne',mul_assoc,pow_two]
  obtain ⟨W,hW⟩ := htrack s (ε/C*s) (ε/2) ht.1 ht.2.le (mul_pos hd ht.1) hρ
    (by rw [hbound]; exact hsmall)
  refine ⟨W,fun x hx => ?_⟩
  have hu (t : ℝ) (h' : t ∈ Icc (0:ℝ) s) :
      ‖quad X t x‖ ≤ R+1 ∧ ∃ v : E, HasDerivAt (fun u => quad X u x) v t ∧
        dist v (X (quad X t x)) ≤ ε/C*s := by
    refine ⟨?_,_,quad_derivative X x t,he x hx t h'⟩
    rw [← dist_zero_right]
    apply (dist_triangle _ x _).trans
    rw [dist_zero_right,add_comm R]
    exact add_le_add ((hn x hx t h').trans (min_le_right _ _)) hx
  obtain ⟨y,hy,hend⟩ := hW (fun u => quad X u x) hu
  rw [quad_initial] at hy
  refine ⟨y,hy.mono ?_,hend.trans_eq hbound⟩
  intro z hz
  obtain ⟨t,h',hzt⟩ := mem_iUnion₂.mp hz
  apply mem_ball.mpr
  apply (dist_triangle z (quad X t x) x).trans_lt
  exact (add_lt_add_of_lt_of_le (mem_ball.mp hzt)
    ((hn x hx t h').trans (min_le_left _ _))).trans_eq (add_halves ε)

end SingleControl.WavePacket.Word
