module
public import SingleControl.SignedOutside
public import Boundary.PairedEscape
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Quantitative shift along the signed wall coordinate -/
@[expose] public noncomputable section
namespace SingleControl.Signed
open Set Filter Metric LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Reversal SingleControl.JointWall SingleControl.Cone.Rough
open Planar.ArcControl SingleControl.CollarWave SingleControl.Pulse.Cartesian
open WavePacket WavePacket.Word
open scoped Topology ContDiff InnerProductSpace
set_option maxHeartbeats 600000

variable {Ω Γ E N : Set Plane} {c : Arcs Ω Γ} {p : Densities c}
  {dom : Domain Ω Γ} {Y : H Ω} {m : Cut.OutwardLift p Y}
  {r t ε δ h u d θ L R T A : ℝ} {f : Frame L} {U K H₀ I : Set ℝ}
  {B : Inlet.Band p t} {q : Window B U u} {F : Finset (Separate.Probe I)}
  {e : Persistent dom B F U} {a : Aligned f c θ} {b : CollarWave.Band f Ω E δ R}
  {W : List (Leg q.levels)} {x y : Plane}

theorem increasing_coordinate {K : Set Plane} {ψ : Plane → ℝ} (g : Extension.Flow K ψ)
    {A : Plane → ℝ} {x : Plane} {k : ℝ} (ha : ContDiffAt ℝ ∞ A x)
    (hs : 0 < k * fderiv ℝ A x (-g.Z x)) :
    ∃ C > 0, ∀ᶠ p : ℝ × Plane in 𝓝 (0,x), 0 < p.1 → C*p.1 ≤ k * A (g.Φ (-p.1) p.2) - k * A p.2 := by
  let D (y : Plane) := k * fderiv ℝ A y (-g.Z y)
  have hc : ContinuousAt D x :=
    continuousAt_const.mul ((ha.continuousAt_fderiv (by simp)).clm_apply
      g.smooth.continuous.continuousAt.neg)
  let C := D x / 2
  have hC : 0 < C := half_pos hs
  have hc' : C < D x := half_lt_self hs
  have hA : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ A y ∧ C < D y := by
    have h₁ : ContDiffAt ℝ 1 A x := ha.of_le (by simp)
    filter_upwards [h₁.eventually (by simp), hc.tendsto.eventually (lt_mem_nhds hc')]
      with y hy hp using ⟨hy.differentiableAt one_ne_zero,hp⟩
  let Φ (p : ℝ × Plane) := g.Φ (-p.1) p.2
  have hΦ : Continuous Φ := g.joint.continuous.comp (continuous_fst.neg.prodMk continuous_snd)
  have ht : Tendsto Φ (𝓝 (0,x)) (𝓝 x) := by
    simpa only [Φ,neg_zero,g.identity] using hΦ.tendsto (0,x)
  obtain ⟨ε,hε,hclose⟩ := Metric.eventually_nhds_iff.mp (ht.eventually hA)
  refine ⟨C,hC,?_⟩
  refine Metric.eventually_nhds_iff.mpr ⟨ε,hε,?_⟩
  rintro ⟨t,y⟩ hty (hp : 0 < t)
  let f (s : ℝ) := k * A (g.Φ (-s) y)
  have hd (s : ℝ) (hs : s ∈ Icc (0:ℝ) t) :
      HasDerivAt f (D (g.Φ (-s) y)) s ∧ C < D (g.Φ (-s) y) := by
    have hsy : dist (s,y) ((0:ℝ),x) < ε := by
      simp only [Prod.dist_eq,Real.dist_eq,sub_zero,abs_of_nonneg hp.le,
        abs_of_nonneg hs.1,max_lt_iff] at hty ⊢
      exact ⟨hs.2.trans_lt hty.1,hty.2⟩
    obtain ⟨ha',hpos⟩ := hclose hsy
    have hpath : HasDerivAt (fun r => g.Φ (-r) y) (-g.Z (g.Φ (-s) y)) s := by
      simpa [Function.comp_def] using
        (g.curve y (-s)).scomp (h := fun r => -r) s (hasDerivAt_id' s).neg
    exact ⟨(ha'.hasFDerivAt.comp_hasDerivAt s hpath).const_mul k,hpos⟩
  obtain ⟨r,hr,heq⟩ := exists_hasDerivAt_eq_slope f (fun s => D (g.Φ (-s) y)) hp
    (fun r hr => (hd r hr).1.continuousAt.continuousWithinAt)
    (fun r hr => (hd r (Ioo_subset_Icc_self hr)).1)
  simp only [f,neg_zero,g.identity,sub_zero] at heq
  exact (le_div_iff₀ hp).mp ((hd _ (Ioo_subset_Icc_self hr)).2.le.trans_eq heq)


theorem signed_lipschitz {A : Plane → ℝ} (ha : ContDiffAt ℝ ∞ A x) (k : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ z in 𝓝 x, k*A x - k*A z ≤ C*dist z x := by
  have hc : ContDiffAt ℝ 1 (fun z => k*A z) x :=
    contDiffAt_const.mul (ha.of_le (by simp))
  obtain ⟨K,V,hV,hL⟩ := hc.exists_lipschitzOnWith
  refine ⟨K + (1:ℝ),by positivity,?_⟩
  filter_upwards [hV] with z hz
  have h := hL.dist_le_mul x (mem_of_mem_nhds hV) z hz
  rw [Real.dist_eq,dist_comm x] at h
  exact ((le_abs_self _).trans h).trans
    (mul_le_mul_of_nonneg_right (by linarith) dist_nonneg)

end SingleControl.Signed
