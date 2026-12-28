module
public import Boundary.HeatSolve
public import Boundary.HeatDifference
public import Boundary.VelocityLady
public import Boundary.FastFlux
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Dirichlet heat bounds for the short injection -/
@[expose] public noncomputable section
namespace SingleControl.Injection
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1200000

variable {Ω Γ : Set Plane} {S M R K A B : ℝ} {x y : Scalar Ω}
  {F G J : ℝ → H Ω} {z w P : ℝ → Scalar Ω}
local notation "τ" => volume.restrict (Icc (0:ℝ) S)

def work (S : ℝ) (F : ℝ → H Ω) := ∫ t in Icc (0:ℝ) S, ‖F t‖^2

theorem work_nonneg (S : ℝ) (F : ℝ → H Ω) : 0 ≤ work S F :=
  integral_nonneg (fun _ => sq_nonneg _)

theorem heat_energy (p : HeatPath 1 S x J) (hj : MemLp J 2 τ) {s : ℝ} (hs : s ∈ Icc 0 S) :
    ‖p.z s‖^2 + work s p.G ≤ ‖x‖^2 + work S J := by
  have ha : MemLp (fun t => J t - (1:ℝ) • p.G t) 2 τ := hj.sub (p.dissipation.const_smul (1:ℝ))
  have h := p.equation.chain p.continuous ha p.dissipation p.gradient hs
  simp only [one_smul,p.initial,intervalIntegral.integral_of_le hs.1] at h
  let m (t : ℝ) := ⟪p.G t,J t-p.G t⟫_ℝ
  have hi : Integrable m τ :=
    (p.dissipation.norm.integrable_mul (hj.sub p.dissipation).norm).mono'
      (p.dissipation.aestronglyMeasurable.inner
        (hj.sub p.dissipation).aestronglyMeasurable) (Eventually.of_forall fun _ => norm_inner_le_norm _ _)
  have hj' := hj.integrable_norm_pow (p := 2) (by norm_num)
  have hg := p.dissipation.integrable_norm_pow (p := 2) (by norm_num)
  have sub : Ioc (0:ℝ) s ⊆ Icc 0 S := Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hs.2)
  have hm := integral_mono (((hi.mono_measure (Measure.restrict_mono_set _ sub)).const_mul 2).add
    (hg.mono_measure (Measure.restrict_mono_set _ sub)))
    (hj'.mono_measure (Measure.restrict_mono_set _ sub)) (by
      intro t
      change 2 * m t + ‖p.G t‖^2 ≤ ‖J t‖^2
      have hsq := sq_nonneg ‖p.G t-J t‖
      rw [norm_sub_sq_real] at hsq
      unfold m
      rw [inner_sub_right,real_inner_self_eq_norm_sq]
      linarith only [hsq])
  rw [integral_add' ((hi.mono_measure (Measure.restrict_mono_set _ sub)).const_mul 2)
    (hg.mono_measure (Measure.restrict_mono_set _ sub)),integral_const_mul] at hm
  have hu := integral_mono_measure (Measure.restrict_mono_set _ sub)
    (Eventually.of_forall (fun _ => sq_nonneg _)) hj'
  unfold work
  rw [integral_Icc_eq_integral_Ioc]
  unfold m at hm
  linarith only [hm,h,hu]

def difference (p : HeatPath 1 S x F) (q : HeatPath 1 S x G)
    (hf : MemLp F 2 τ) (hg : MemLp G 2 τ) : HeatPath 1 S (0 : Scalar Ω) (F-G) where
  z := p.z-q.z
  G := p.G-q.G
  initial := by simp [p.initial,q.initial]
  continuous := p.continuous.sub q.continuous
  gradient := by
    filter_upwards [p.gradient,q.gradient] with s hp hq using hp.sub hq
  dissipation := p.dissipation.sub q.dissipation
  equation := by
    refine (p.equation.sub q.equation (hf.sub (p.dissipation.const_smul (1:ℝ)))
      (hg.sub (q.dissipation.const_smul (1:ℝ)))).congr_flux ?_
    exact Eventually.of_forall fun t => by simp only [Pi.sub_apply,one_smul]; abel

end SingleControl.Injection
