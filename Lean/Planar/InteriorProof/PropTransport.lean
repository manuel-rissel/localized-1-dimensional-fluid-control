module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.InteriorProof.PropAdjoint

/-!
# Transport of the defect and propagation between patches

The product rule along the transport uses joint continuity of the evolution on time
and one vector, and differentiability on fixed smooth tests. It does not
require differentiability of the operator in norm.
-/

@[expose] public section
noncomputable section
namespace Planar.Interior
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology ContDiff InnerProductSpace

variable {Ω Γ D : Set Plane} {E : Submodule ℝ (X Ω)}

/-- A product rule for a moving test in a weak equation. -/
theorem moving_test_derivative {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (A : ℝ → H →ₗ[ℝ] ℝ) (hA : Continuous (fun q : ℝ × H => A q.1 q.2))
    {f : ℝ → H} {t a : ℝ} {v : H}
    (hd : HasDerivAt (fun r => A r (f t)) a t) (hf : HasDerivAt f v t) :
    HasDerivAt (fun r => A r (f r)) (a + A t v) t := by
  rw [hasDerivAt_iff_tendsto_slope_zero] at hd hf ⊢
  have htime : Tendsto (fun h : ℝ => t+h) (𝓝[≠] 0) (𝓝 t) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := t)).add
      (show Tendsto (fun h : ℝ => h) (𝓝[≠] 0) (𝓝 (0:ℝ)) from nhdsWithin_le_nhds)
  have hv := (hA.tendsto (t,v)).comp (htime.prodMk_nhds hf)
  apply (hd.add hv).congr'
  filter_upwards with h
  change h⁻¹ • (A (t+h) (f t) - A t (f t)) + A (t+h) (h⁻¹ • (f (t+h)-f t)) =
    h⁻¹ • (A (t+h) (f (t+h)) - A t (f t))
  rw [map_smul,map_sub,← smul_add]
  congr 1
  abel

namespace VorticityEvolution
variable (e : VorticityEvolution Ω D) {dom : Domain Ω Γ} (s : Sampling dom D)

def defect (ψ : Scalar Ω) (t : ℝ) : Scalar Ω →ₗ[ℝ] ℝ :=
  innerₗ _ (e.evolve ψ t - s.cut.adjoint (e.evolve ψ t))

theorem defect_joint (ψ : Scalar Ω) :
    Continuous (fun q : ℝ × Scalar Ω => e.defect s ψ q.1 q.2) := by
  have hc : Continuous (fun q : ℝ × Scalar Ω =>
      ⟪ψ,e.U q.1 (q.2 - s.cut q.2)⟫_ℝ) :=
    continuous_const.inner (e.joint.comp
      (continuous_fst.prodMk (continuous_snd.sub (s.cut.continuous.comp continuous_snd))))
  convert hc using 1
  funext q
  change ⟪e.evolve ψ q.1 - s.cut.adjoint (e.evolve ψ q.1), q.2⟫_ℝ = _
  rw [inner_sub_left,ContinuousLinearMap.adjoint_inner_left,e.evolve_pair,e.evolve_pair,
    map_sub,inner_sub_right]

/-- The transport identity, for any smooth transported family in the L² test domain. -/
theorem transport_identity (hi : e.Invariant E) (ha : e.AnalyticResponse)
    (hD : IsOpen D) (hsub : D ⊆ Ω) (hne : D.Nonempty)
    (hl : LocalCurls E D) {ψ : Scalar Ω} (hψ : CurlOrthogonal E ψ)
    {f : ℝ → Scalar Ω} (ht : ∀ t, f t ∈ patchTests Ω Ω)
    (hv : ∀ t, HasDerivAt f (-e.transport (f t)) t) (t : ℝ) :
    ⟪e.evolve ψ t - s.cut.adjoint (e.evolve ψ t), f t⟫_ℝ =
      ⟪ψ - s.cut.adjoint ψ, f 0⟫_ℝ := by
  let g := fun r => e.defect s ψ r (f r)
  have hz (r : ℝ) : HasDerivAt g 0 r := by
    have h : HasDerivAt (fun u => e.defect s ψ u (f r))
        (e.defect s ψ r (e.transport (f r))) r :=
      e.defect_derivative hi ha hD hsub hne hl s hψ (ht r) r
    have h' := moving_test_derivative _ (e.defect_joint s ψ) h (hv r)
    rw [map_neg,add_neg_cancel] at h'
    exact h'
  have eq : g t = g 0 := is_const_of_deriv_eq_zero (fun r => (hz r).differentiableAt)
    (fun r => (hz r).deriv) t 0
  change ⟪e.evolve ψ t - s.cut.adjoint (e.evolve ψ t), f t⟫_ℝ =
    ⟪e.evolve ψ 0 - s.cut.adjoint (e.evolve ψ 0), f 0⟫_ℝ at eq
  rwa [e.evolve_zero] at eq

end VorticityEvolution

/-- Agreement of every orthogonal vorticity with its own polynomial on B. -/
def PatchAgreement {dom : Domain Ω Γ} (s : Sampling dom D)
    (E : Submodule ℝ (X Ω)) (B : Set Plane) : Prop :=
  ∀ ψ : Scalar Ω, CurlOrthogonal E ψ →
    ∀ f ∈ patchTests Ω B, ⟪ψ,f⟫_ℝ = ⟪s.cut.adjoint ψ,f⟫_ℝ

/-- Smooth tests on B' can be pulled back along the transport to B. -/
def VorticityEvolution.Carries (e : VorticityEvolution Ω D) (t : ℝ) (B B' : Set Plane) : Prop :=
  ∀ z ∈ patchTests Ω B', ∃ f : ℝ → Scalar Ω, f t = z ∧ f 0 ∈ patchTests Ω B ∧
    (∀ r, f r ∈ patchTests Ω Ω) ∧ ∀ r, HasDerivAt f (-e.transport (f r)) r

theorem PatchAgreement.transport {dom : Domain Ω Γ} {s : Sampling dom D}
    {B B' : Set Plane} (h : PatchAgreement s E B)
    {e : VorticityEvolution Ω D} (hi : e.Invariant E) (ha : e.AnalyticResponse)
    (hD : IsOpen D) (hsub : D ⊆ Ω) (hne : D.Nonempty)
    (hl : LocalCurls E D) {t : ℝ} (hc : e.Carries t B B') : PatchAgreement s E B' := by
  intro ψ hψ z hz
  obtain ⟨f,rfl,hb,ht,hv⟩ := hc z hz
  have hback := e.orthogonal hi hψ (-t)
  have eq := e.transport_identity s hi ha hD hsub hne hl hback ht hv t
  rw [e.evolve_inverse,inner_sub_left,inner_sub_left,h _ hback _ hb,
    sub_self,sub_eq_zero] at eq
  exact eq

end Planar.Interior
