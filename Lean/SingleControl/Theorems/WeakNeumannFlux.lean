module
public import SingleControl.Theorems.WeakNeumann
public import SingleControl.PoleResidual
public import Planar.WallData.Orbit

/-! # Prescribed weak normal data in arclength

Representing a weak normal trace by an L² function of arclength adds no
smoothness requirement. Testing with one on the closure gives zero flux.
For every such prescribed datum, the Neumann solution reconstructs the
velocity at every square-integrable curl.
-/

@[expose] public noncomputable section
namespace SingleControl.Theorems.WeakNeumann
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SobolevSpace SobolevSpace.GraphSpace
open scoped Sobolev Topology InnerProductSpace ContDiff

variable {Ω Γ : Set Plane} {dom : Domain Ω Γ} {c : Planar.WallData.Wall dom}
  {q : Lp ℝ 2 (volume.restrict (Ico (0:ℝ) c.L))} {u v : H1 Ω}

/-- The divergence-free Green identity in the positive unit-speed
coordinate of the wall. -/
def FluxOn (c : Planar.WallData.Wall dom)
    (q : Lp ℝ 2 (volume.restrict (Ico (0:ℝ) c.L))) (u : H1 Ω) : Prop :=
  ∀ (φ : Plane → ℝ) (h : ContDiff ℝ ∞ φ) (k : HasCompactSupport φ),
    ⟪gradTest Ω φ h k,u.val 0⟫_ℝ = ∫ s in Ico (0:ℝ) c.L, φ (c.path s) * q s

theorem FluxOn.sol (hu : FluxOn c q u) : DriftCompare.Sol (u.val 0) := by
  intro φ h k hs
  rw [hu φ h k]
  have he (s : ℝ) : φ (c.path s) = 0 := by
    by_contra hn
    have hi : c.path s ∈ Ω := hs (subset_tsupport _ hn)
    exact (c.mem s).2 (dom.isOpen.interior_eq.symm ▸ hi)
  simp [he]

theorem FluxOn.total (hu : FluxOn c q u) : (∫ s in Ico (0:ℝ) c.L, q s) = 0 := by
  obtain ⟨φ,hφ,hk,he⟩ := Pole.cutoff dom
  have hg : gradTest Ω φ hφ hk = 0 := by
    apply Lp.ext
    filter_upwards [gradTest_ae Ω φ hφ hk,ae_restrict_mem dom.isOpen.measurableSet,
      Lp.coeFn_zero Vec 2 (volume.restrict Ω)] with x hx hi h₀
    have h : φ =ᶠ[𝓝 x] fun _ => 1 := he x (subset_closure hi)
    rw [hx,h₀,Pi.zero_apply]
    simp [Spatial.gradient,h.fderiv_eq (𝕜 := ℝ)]
  have h1 (s : ℝ) : φ (c.path s) = 1 := (he _ (c.mem s).1).self_of_nhds
  simpa only [hg,inner_zero_left,h1,one_mul] using (hu φ hφ hk).symm

/-- The full Sobolev normal functional is determined by the prescribed
arclength data. -/
theorem FluxOn.iff_normal (hu : FluxOn c q u) (v : H1 Ω) :
    FluxOn c q v ↔ normal dom (v.val 0) = normal dom (u.val 0) := by
  rw [normal_eq_iff]
  constructor
  · intro hv φ h k
    rw [inner_sub_right,hv φ h k,hu φ h k,sub_self]
  intro hn φ h k
  have he := hn φ h k
  rw [inner_sub_right,hu φ h k] at he
  exact sub_eq_zero.mp he

/-- The boundary case of Lemma 3.1 for a prescribed L² arclength
representative of the normal trace, with no smooth lifting assumption. -/
theorem lemma_3_1_arclength (hu : FluxOn c q u) :
    (∫ s in Ico (0:ℝ) c.L, q s) = 0 ∧
    ∃ p, Solves dom (normal dom (u.val 0)) p ∧
      (∀ r, Solves dom (normal dom (u.val 0)) r → r = p) ∧
      DriftCompare.Sol (grad dom p) ∧
      ∃ U : H1 Ω, U.val 0 = grad dom p ∧ curlJet Ω U.val = 0 ∧
        FluxOn c q U ∧ u = U + dom.tangent (curlJet Ω u.val) ∧
        ∀ w : Scalar Ω, ∀ v : H1 Ω,
          FluxOn c q v ∧ IsCurl v w ↔ v = U + dom.tangent w := by
  obtain ⟨_,p,hp,hr,hg,U,hU,hc,hn,he,hw⟩ := lemma_3_1 dom u hu.sol
  refine ⟨hu.total,p,hp,hr,hg,U,hU,hc,(hu.iff_normal U).mpr hn,he,fun w v => ?_⟩
  rw [hu.iff_normal v,hw w v]

end SingleControl.Theorems.WeakNeumann
