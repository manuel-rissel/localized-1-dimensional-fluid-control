module
public import SingleControl.InvisibleFirst
public import SingleControl.InvisibleActive

/-! # Independent assignment of any finite collection of active projections -/

@[expose] public noncomputable section
namespace SingleControl.Invisible
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace

variable {Ω Γ : Set Plane} {ν T : ℝ}

open EndpointRank Planar.ArcControl
variable {c : Arcs Ω Γ} {φ : ℝ → ℝ} {a : ℝ}
  (m : DirichletModes Ω) {k : ℕ}

theorem block_orthogonal {r t : ℝ} (h : r ≠ t) (Z : Scalar Ω) :
    ⟪block m r Z,block m t Z⟫_ℝ = 0 := by
  rw [block_apply,block_apply,sum_inner]
  apply Finset.sum_eq_zero
  intro i hi
  rw [inner_sum]
  apply Finset.sum_eq_zero
  intro j hj
  have hn : i ≠ j := fun e => h (((level_mem m).mp hi).symm.trans
    ((congrArg m.l e).trans ((level_mem m).mp hj)))
  rw [real_inner_smul_right,real_inner_smul_left,m.e.orthonormal.inner_eq_zero hn,mul_zero,mul_zero]

def observations (Z : Scalar Ω) (r : Fin k → ℝ) :
    X Ω →L[ℝ] EuclideanSpace ℝ (Fin k) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin k => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun j => (innerSL ℝ (block m (r j) Z)).comp (curl Ω)))

theorem observations_apply (Z : Scalar Ω) (r : Fin k → ℝ) (x : X Ω) (j : Fin k) :
    observations m Z r x j = ⟪curl Ω x,block m (r j) Z⟫_ℝ := by
  rw [real_inner_comm]
  rfl

theorem active_response (dom : Domain Ω Γ) (Z : Scalar Ω) (r : Fin k → ℝ)
    (hr : Function.Injective r) (j : Fin k) :
    observations m Z r (reconstruction dom.curl_bijective (block m (r j) Z)) =
      ‖block m (r j) Z‖^2 • EuclideanSpace.basisFun (Fin k) ℝ j := by
  ext i
  rw [observations_apply,curl_reconstruction,EuclideanSpace.basisFun_apply,
    PiLp.smul_apply,smul_eq_mul]
  change _ = _ * (PiLp.single 2 j (1:ℝ) : EuclideanSpace ℝ (Fin k)) i
  rw [PiLp.single_apply]
  by_cases h : i = j
  · subst i
    simp
  · rw [ite_eq_right h,mul_zero,block_orthogonal m (hr.ne (Ne.symm h))]

theorem active_full (dom : Domain Ω Γ) (Z : Scalar Ω) (r : Fin k → ℝ)
    (hr : Function.Injective r) (hb : ∀ j, block m (r j) Z ≠ 0) :
    images m ((observations m Z r).comp (reconstruction dom.curl_bijective).toContinuousLinearMap)
      Z = ⊤ := by
  apply top_unique
  rw [← (EuclideanSpace.basisFun (Fin k) ℝ).toBasis.span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨j,rfl⟩
  let K := images m ((observations m Z r).comp
    (reconstruction dom.curl_bijective).toContinuousLinearMap) Z
  have hm : observations m Z r (reconstruction dom.curl_bijective (block m (r j) Z)) ∈ K :=
    Submodule.subset_span ⟨_,block_ne m (hb j),rfl⟩
  rw [active_response m dom Z r hr j] at hm
  exact (K.smul_mem_iff (pow_ne_zero 2 (norm_ne_zero_iff.mpr (hb j)))).mp hm

/-- Choose the eigenvalues freely among the nonvanishing blocks. -/
theorem independent (dom : Domain Ω Γ) (p : Densities c) (hφ : Inlet.Trace c φ)
    (hne : ∃ y, φ y ≠ 0) (hν : 0 < ν) (ha : 0 < a) (hat : a < T) :
    ∃ Z : Scalar Ω, HarmonicExtension c φ Z ∧ {r | block m r Z ≠ 0}.Infinite ∧
      ∀ (k : ℕ) (r : Fin k → ℝ), Function.Injective r → (∀ j, block m (r j) Z ≠ 0) →
        ∃ u : EuclideanSpace ℝ (Fin k) → space a T true, Tendsto u (𝓝 0) (𝓝 0) ∧
          ∀ᶠ y in 𝓝 0, ∃ x, wallEnd p φ ν a T 0 0 (u y) x ∧
            ∀ j, ⟪curl Ω x,block m (r j) Z⟫_ℝ = y j := by
  obtain ⟨Z,P,hZ,h0,han,he,hmode⟩ := modal_law dom p hφ hν ha hat
  refine ⟨Z,hZ,infinite_blocks m dom hφ hne hZ,fun k r hr hb => ?_⟩
  let L := observations m Z r
  let i := weaken a T true
  have hL : AnalyticOnNhd ℝ (L ∘ P) univ := fun u hu => (L.analyticAt _).comp (han u hu)
  have hf := (derivative_range dom hν hat m Z P han (hmode m) L).trans (active_full m dom Z r hr hb)
  obtain ⟨u,hu,hw⟩ := smooth_inverse hL (by simp [h0]) hf
  refine ⟨u,hu,?_⟩
  filter_upwards [hw] with y hy
  refine ⟨_,(he _ _).mpr rfl,fun j => ?_⟩
  rw [← observations_apply]
  exact congrArg (fun v : EuclideanSpace ℝ (Fin k) => v j) hy

end SingleControl.Invisible
