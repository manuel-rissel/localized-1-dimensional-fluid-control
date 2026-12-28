module
public import SingleControl.Interior
public import Boundary.ScalarSkew
public import PDE.Spaces.Sobolev.Approximation.Density.ClassicalDerivatives

/-!
# Matching the interior statement to the physical definitions

Compare the three radial factors in Euclidean coordinates and identify
the weak zero normal trace with orthogonality to all H¹ gradients.
-/

@[expose] public noncomputable section
namespace SingleControl.Interior
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar SobolevSpace SobolevSpace.GraphSpace
open scoped Topology ContDiff InnerProductSpace Real
variable {Ω ω₀ : Set Plane} {a : ℝ} {z : Plane}
set_option maxHeartbeats 1600000

/-- Orthogonality to every H¹ gradient, with both components understood
as distributional derivatives. No boundary restriction is imposed on p. -/
def Orthogonal (Ω : Set Plane) (u : H Ω) : Prop :=
  ∀ (p : Vec → ℝ) (G : Vec → Vec),
    MemLp p 2 (volume.restrict (region Ω)) → MemLp G 2 (volume.restrict (region Ω)) →
    (∀ i, HasWeakDerivativeOn (region Ω) [i] p (fun x => G x i)) →
    (∫ x in region Ω, ⟪u (vectorEquiv.symm x), G x⟫_ℝ) = 0

theorem orthogonal_iff (d : SmoothDomain Ω) (u : H Ω) :
    Orthogonal Ω u ↔ u ∈ Solenoidal Ω := by
  constructor
  · intro hu
    rw [mem_solenoidal_iff]
    intro φ hφ hk
    let p := φ ∘ vectorEquiv.symm
    have hp : ContDiff ℝ ∞ p := hφ.comp vectorEquiv.symm.contDiff
    have hc : HasCompactSupport p := hk.comp_homeomorph vectorEquiv.symm.toHomeomorph
    have he : euclidGrad p = gradient φ ∘ vectorEquiv.symm := by
      funext x
      simpa only [p,Function.comp_apply,ContinuousLinearEquiv.apply_symm_apply]
        using grad_pull hφ (vectorEquiv.symm x)
    have hG : MemLp (euclidGrad p) 2 (volume.restrict (region Ω)) := by
      rw [he]
      exact ((continuous_gradient hφ).comp vectorEquiv.symm.continuous).memLp_of_hasCompactSupport
        ((compact_gradient hk).comp_homeomorph vectorEquiv.symm.toHomeomorph)
    have h := hu p (euclidGrad p) (hp.continuous.memLp_of_hasCompactSupport hc) hG
      (fun j => hasWeakDerivativeOn_iteratedPartialDeriv hp [j])
    rw [← coord_integral d.isOpen] at h
    refine (integral_congr_ae ?_).trans h
    filter_upwards with x
    simp only [p,ContinuousLinearEquiv.symm_apply_apply,grad_pull hφ,real_inner_comm]
  · intro hu p G hp hG hd
    have hg := hG.comp_measurePreserving (coord_volume d.isOpen)
    let W := hg.toLp (G ∘ vectorEquiv)
    have he : ∀ᵐ x ∂volume.restrict (region Ω), W (vectorEquiv.symm x) = G x := by
      filter_upwards [(inverse_volume d.isOpen).quasiMeasurePreserving.ae_eq_comp
        hg.coeFn_toLp] with x hx
      simpa only [Function.comp_apply,vectorEquiv.apply_symm_apply] using hx
    have hlim : GradientLimit Ω W := by
      apply gradientLimit_of_euclid d.isOpen
      intro ε hε
      obtain ⟨q,hq,k,hk⟩ := atlas_density (region_open d.isOpen) (region_bounded d.bounded)
        d.wall.graphBoundary p G hp hG hd ε hε
      refine ⟨q,hq,k,lt_of_eq_of_lt (eLpNorm_congr_ae ?_) hk⟩
      filter_upwards [he] with x hx
      rw [hx]
      rfl
    obtain ⟨q,hq,k,ht⟩ := hlim
    have hz : ⟪W,u⟫_ℝ = 0 :=
      tendsto_nhds_unique (ht.inner (𝕜 := ℝ) (tendsto_const_nhds (x := u)))
        (tendsto_const_nhds.congr fun n => (hu (q n) (hq n) (k n)).symm)
    rw [real_inner_comm,L2.inner_def,← (inverse_volume d.isOpen).integral_comp
      vectorEquiv.symm.toHomeomorph.toMeasurableEquiv.measurableEmbedding] at hz
    refine (integral_congr_ae ?_).trans hz
    filter_upwards [he] with x hx
    rw [hx]

/-- Section 2.1's glued exponential, radial cutoff and small bump. -/
def Λ (s : ℝ) := if 0 < s then Real.exp (-1 / s) else 0
def χ (b B s : ℝ) := Λ (B-s) / (Λ (B-s) + Λ (s-b))
def bump (r s : ℝ) := Λ (1-s^2/r^2)
def J (x : Plane) : Plane := (-x.2,x.1)
def Z (z : Plane) (h : ℝ → ℝ) (x : Plane) : Plane :=
  h (Real.sqrt (Profile.sq (x-z))) • J (x-z)

def formula (a : ℝ) (z x : Plane) : Vec :=
  vectorEquiv (Z z (χ (2*a) (5*a/2)) x +
    (Z (z + (a,0)) (χ (a/20) (a/10)) x +
      Z (z + (a*Real.cos (π/3),a*Real.sin (π/3))) (bump (a/1000)) x))

theorem formula_eq (ha : 0 < a) (z : Plane) : formula a z = Profile.W a z := by
  have hΛ : Λ = FlowAnalysis.Cutoff.theta :=
    funext fun s => (FlowAnalysis.Cutoff.theta_formula s).symm
  have hp : (a * Real.cos (π/3),a * Real.sin (π/3)) = Profile.p a := by
    rw [Real.cos_pi_div_three,Real.sin_pi_div_three,Profile.p]
    congr 1 <;> ring
  have hsq (x : Plane) : 0 ≤ Profile.sq x := by unfold Profile.sq; positivity
  funext x
  simp only [formula,hp,Profile.W,Function.comp_apply,Profile.raw,Profile.atCentre,Profile.spin,
    Profile.coreCut,Profile.c,Z,J,χ,bump,hΛ,ControlFoundations.RadialCutoffs.χ,
    FlowAnalysis.Cutoff.seedCoefficient_formula (by positivity : 0 < a/1000),
    ← sub_eq_add_neg,Real.sq_sqrt (hsq _),Prod.smul_mk,smul_eq_mul,mul_neg,neg_mul]

/-- Restrict the literal analytic formula to the domain as an L² class. -/
def field (Ω : Set Plane) (ha : 0 < a) (z : Plane) : H Ω :=
  ofTest Ω (formula a z) (by rw [formula_eq ha]; exact (Profile.smooth ha z).continuous)
    (by rw [formula_eq ha]; exact Profile.compact ha z)

/-- The physical form of Theorem 2.1. The choice b = 0 gives its
original time interval. All finite observation maps are allowed. -/
theorem interior_control (d : SmoothDomain Ω) (hsub : ω₀ ⊆ Ω)
    (ha : 0 < a) (hω : ClosedDisk z (3*a) ⊆ ω₀)
    {ν T ε : ℝ} (hν : 0 < ν) (hT : 0 < T) (hε : 0 < ε)
    {k : ℕ} {u₀ : H Ω} (hu : Orthogonal Ω u₀)
    {F : ℝ → H Ω} (hf : MemLp F 2 (volume.restrict (Ioo 0 T)))
    (v : X Ω) (L : X Ω →L[ℝ] EuclideanSpace ℝ (Fin k))
    {b : ℝ} (hb : 0 ≤ b) (hbt : b < T) :
    ∃ α : ℝ → ℝ, ContDiff ℝ ∞ α ∧ HasCompactSupport α ∧ tsupport α ⊆ Ioo b T ∧
      ∃ y : X Ω, Solves Ω ν T u₀ (fun t => F t + α t • field Ω ha z) y ∧
        ‖y-v‖ < ε ∧ L y = L v := by
  obtain ⟨_,_,_,_,w,he,h⟩ := theorem_2_1 d hsub ha hω
  have hfield : field Ω ha z = val Ω w := by
    apply Lp.ext
    rw [← formula_eq ha] at he
    unfold field ofTest
    exact MemLp.coeFn_toLp _ |>.trans he.symm
  rw [hfield]
  exact h ν T ε hν hT hε k u₀ ((orthogonal_iff d u₀).mp hu) F hf v L b hb hbt

end SingleControl.Interior
