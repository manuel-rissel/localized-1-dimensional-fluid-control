module

public import Boundary.Jet
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# The stream function on a simply connected region

We isolate the scalar Dirichlet Poisson problem with H² regularity. Its weak
gradient identity uses unrestricted tests to encode the zero boundary value.
Rotating this gradient produces a tangent H¹ velocity with the prescribed
curl. The vanishing normal trace uses symmetry of second derivatives of a
smooth test function. No boundary differentiation of the solution is needed.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped InnerProductSpace

namespace LocalizedBoundary.Spatial

/-- The positive quarter-turn J(x₁,x₂) = (−x₂,x₁). -/
def turn : Vec →L[ℝ] Vec :=
  (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0 : Vec →L[ℝ] ℝ).smulRight
      (EuclideanSpace.single 1 (1 : ℝ)) -
  (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1 : Vec →L[ℝ] ℝ).smulRight
      (EuclideanSpace.single 0 (1 : ℝ))

@[simp] theorem turn_zero (u : Vec) : turn u 0 = -u 1 := by
  simp [turn]

@[simp] theorem turn_one (u : Vec) : turn u 1 = u 0 := by
  simp [turn]

theorem inner_turn (u v : Vec) : ⟪u, turn v⟫_ℝ = -⟪turn u, v⟫_ℝ := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm, add_comm]

/-- Identify the differential of a scalar test with its Euclidean gradient. -/
def gradMap : (Plane →L[ℝ] ℝ) →L[ℝ] Vec :=
  (ContinuousLinearMap.apply ℝ ℝ ((1, 0) : Plane)).smulRight
      (EuclideanSpace.single 0 (1 : ℝ)) +
  (ContinuousLinearMap.apply ℝ ℝ ((0, 1) : Plane)).smulRight
      (EuclideanSpace.single 1 (1 : ℝ))

@[simp] theorem gradMap_zero (u : Plane →L[ℝ] ℝ) : gradMap u 0 = u (1, 0) := by
  simp [gradMap]

@[simp] theorem gradMap_one (u : Plane →L[ℝ] ℝ) : gradMap u 1 = u (0, 1) := by
  simp [gradMap]

theorem smooth_gradient {q : Plane → ℝ} (hq : ContDiff ℝ (⊤ : ℕ∞) q) :
    ContDiff ℝ (⊤ : ℕ∞) (gradient q) := by
  change ContDiff ℝ (⊤ : ℕ∞) (gradMap ∘ fderiv ℝ q)
  exact gradMap.contDiff.comp (hq.fderiv_right (by simp))

theorem divergence_turn_gradient {q : Plane → ℝ} (hq : ContDiff ℝ (⊤ : ℕ∞) q)
    (x : Plane) : divergence (turn ∘ gradient q) x = 0 := by
  have hs := (hq.contDiffAt (x := x)).isSymmSndFDerivAt (by simp)
  have h₁ := (smooth_gradient hq).differentiable (by simp) x
  have h₂ := (hq.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiable (by simp) x
  have hd : fderiv ℝ (gradient q) x = gradMap.comp (fderiv ℝ (fderiv ℝ q) x) :=
    (gradMap.hasFDerivAt.comp x h₂.hasFDerivAt).fderiv
  unfold divergence
  rw [fderiv_comp x turn.differentiableAt h₁, turn.fderiv, hd, Fin.sum_univ_two]
  simp [axis, hs (1, 0) (0, 1)]

variable {Ω : Set Plane}

/-- The quarter-turn acts on L² classes, and hence on all three parts of a jet. -/
def turnField (Ω : Set Plane) : H Ω →L[ℝ] H Ω :=
  turn.compLpL 2 (volume.restrict Ω)

theorem turnField_ae (u : H Ω) :
    ∀ᵐ x ∂volume.restrict Ω, turnField Ω u x = turn (u x) :=
  turn.coeFn_compLpL u

theorem integral_turn (q : Plane → Vec) (u : H Ω) :
    (∫ x in Ω, ⟪q x, turnField Ω u x⟫_ℝ) = -(∫ x in Ω, ⟪turn (q x), u x⟫_ℝ) := by
  rw [← integral_neg]
  apply integral_congr_ae
  filter_upwards [turnField_ae u] with x hx
  rw [hx, inner_turn]

def turnJet (u : Jet Ω) : Jet Ω :=
  WithLp.toLp 2 (fun i => turnField Ω (u i))

theorem turnJet_mem {u : Jet Ω} (hu : u ∈ H1 Ω) : turnJet u ∈ H1 Ω := by
  rw [mem_H1_iff] at hu ⊢
  intro φ hφ hk hs i
  have h := hu (turn ∘ φ) (turn.contDiff.comp hφ) (hk.comp_left (map_zero turn))
    ((tsupport_comp_subset (map_zero turn) φ).trans hs) i
  have he (x : Plane) : fderiv ℝ (turn ∘ φ) x = turn.comp (fderiv ℝ φ x) :=
    (turn.hasFDerivAt.comp x (hφ.differentiable (by simp) x).hasFDerivAt).fderiv
  change (∫ x in Ω, ⟪φ x, turnField Ω (u i.succ) x⟫_ℝ) =
    -(∫ x in Ω, ⟪fderiv ℝ φ x (axis i), turnField Ω (u 0) x⟫_ℝ)
  rw [integral_turn, integral_turn (fun x => fderiv ℝ φ x (axis i))]
  simp only [Function.comp_apply, he, ContinuousLinearMap.comp_apply] at h
  exact congrArg Neg.neg h

/-- The weak gradient of the zero extension of ψ is the extension of G.
In particular, this encodes the homogeneous Dirichlet condition. -/
def ZeroTraceGradient (ψ : Scalar Ω) (G : H Ω) : Prop :=
  ∀ φ : Plane → Vec, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
    (∫ x in Ω, ⟪φ x, G x⟫_ℝ) = -(∫ x in Ω, ψ x * divergence φ x)

theorem ZeroTraceGradient.tangent {ψ : Scalar Ω} {G : H Ω} (h : ZeroTraceGradient ψ G) :
    turnField Ω G ∈ Solenoidal Ω := by
  rw [mem_solenoidal_iff]
  intro q hq hk
  rw [integral_turn]
  have hi := h (turn ∘ gradient q) (turn.contDiff.comp (smooth_gradient hq))
    ((compact_gradient hk).comp_left (map_zero turn))
  simp only [divergence_turn_gradient hq, mul_zero, integral_zero, neg_zero,
    Function.comp_apply] at hi
  exact neg_eq_zero.mpr hi

/-- Scalar elliptic input. Given L² data, solve Δψ = ω with zero trace and
gradient G in H¹. The last equality is the trace of the Hessian. -/
def DirichletPoisson (Ω : Set Plane) : Prop :=
  ∀ ω : Scalar Ω, ∃ (ψ : Scalar Ω) (G : H1 Ω), ZeroTraceGradient ψ (G.val 0) ∧
    ∀ᵐ x ∂volume.restrict Ω, G.val 1 x 0 + G.val 2 x 1 = ω x

theorem curl_surjective (hp : DirichletPoisson Ω) : Function.Surjective (curl Ω) := by
  intro ω
  obtain ⟨ψ, G, hG, hΔ⟩ := hp ω
  let u : X Ω := ⟨turnJet G.val, turnJet_mem G.property, hG.tangent⟩
  refine ⟨u, Lp.ext ?_⟩
  filter_upwards [curlJet_ae Ω u.val, turnField_ae (G.val 1), turnField_ae (G.val 2), hΔ]
    with x hx h₁ h₂ hω
  refine hx.trans ?_
  change turnField Ω (G.val 1) x 1 - turnField Ω (G.val 2) x 0 = ω x
  rw [h₁, h₂, turn_one, turn_zero, sub_neg_eq_add, hω]

theorem curl_bijective (hΩ : IsOpen Ω)
    (hg : ∀ u : X Ω, curl Ω u = 0 → GradientLimit Ω (val Ω u))
    (hp : DirichletPoisson Ω) : Function.Bijective (curl Ω) :=
  ⟨curl_injective hΩ hg, curl_surjective hp⟩

end LocalizedBoundary.Spatial
