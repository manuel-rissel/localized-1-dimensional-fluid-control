module
public import SingleControl.UniformReturnCorrectors
public import Boundary.GalerkinTime

/-! The large leading velocity enters the exponent linearly in inverse
time. Polarization transfers the smooth Euler gradient bound to arbitrary
energy errors in the weak kinetic equation. -/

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

variable {P Q : Data Ω} {k : VelocityInterpolation Ω K}

theorem nonlinear_pairing (dom : Domain Ω Γ) (k : VelocityInterpolation Ω K)
    (hQ : Q ∈ valid dom) (v : X Ω) :
    ⟪val Ω v,curlVelocity dom (selfAdvection Q)⟫_ℝ =
      convectionForm k (state dom Q) (state dom Q) v := by
  have h := drift_pairing dom k 0 hQ v
  simpa only [drift,selfAdvection,zero_smul,zero_sub,map_neg,inner_neg_right,
    zero_mul,neg_zero,neg_inj] using h

theorem linearized_pairing (dom : Domain Ω Γ) (k : VelocityInterpolation Ω K)
    (hP : P ∈ valid dom) (hQ : Q ∈ valid dom) :
    ⟪curlVelocity dom Q.1,curlVelocity dom (linearized P Q)⟫_ℝ =
      -convectionForm k (state dom Q) (state dom Q) (state dom P) := by
  have he : selfAdvection (P+Q) = selfAdvection P + linearized P Q + selfAdvection Q := by
    simp only [selfAdvection,linearized,Prod.fst_add,Prod.snd_add,add_apply,map_add]
    abel
  have h := nonlinear_pairing dom k ((valid dom).add_mem hP hQ) (state dom Q)
  have h' : state dom (P+Q) = state dom P + state dom Q := map_add _ _ _
  rw [he,map_add,map_add,inner_add_right,inner_add_right,nonlinear_pairing dom k hP,
    nonlinear_pairing dom k hQ,h',convectionForm_add_left,convectionForm_add_middle,
    convectionForm_add_middle,k.convection_diagonal dom (state dom P),
    dom.skew_transport k (state dom Q) (state dom P) (state dom Q)] at h
  change ⟪val Ω (state dom Q),_⟫_ℝ = _
  linarith only [h]

def Dominated (dom : Domain Ω Γ) (k : VelocityInterpolation Ω K) (M : ℝ) (P : Data Ω) :=
  ∀ v : X Ω, |convectionForm k v v (state dom P)| ≤ M * ‖val Ω v‖^2

theorem leading (dom : Domain Ω Γ) (k : VelocityInterpolation Ω K)
    (hP : P ∈ valid dom)
    (hp : ∀ Q ∈ valid dom,
      |⟪curlVelocity dom Q.1,curlVelocity dom (linearized P Q)⟫_ℝ| ≤
        M * ‖curlVelocity dom Q.1‖^2) : Dominated dom k M P := by
  let B := {v : X Ω | |convectionForm k v v (state dom P)| ≤ M * ‖val Ω v‖^2}
  have hb : IsClosed B := by
    have hc : Continuous (fun v : X Ω => convectionForm k v v (state dom P)) := by
      unfold convectionForm
      exact (continuous_finsetSum _ fun i _ =>
        continuous_const.inner (𝕜 := ℝ) (k.continuous_stress i)).neg
    exact isClosed_le hc.abs (continuous_const.mul (((val Ω).continuous.norm).pow 2))
  intro v
  apply closure_minimal (s := Seed.smoothCurl Ω) _ hb ((Seed.smoothCurl_dense dom) v)
  intro z hz
  let Q := pack dom ⟨curl Ω z,hz⟩
  have hQ : Q ∈ valid dom := pack_valid _ _
  have e : state dom Q = z := reconstruction_curl dom.curl_bijective z
  have h := hp Q hQ
  rw [linearized_pairing dom k hP hQ,abs_neg,show curlVelocity dom Q.1 =
    val Ω (state dom Q) from rfl,e] at h
  exact h

theorem Dominated.neg (hp : Dominated dom k M P) : Dominated dom k M (-P) := by
  intro z
  have he : state dom (-P) = -state dom P := map_neg _ _
  have hv : convectionForm k z z (-state dom P) = -convectionForm k z z (state dom P) := by
    simp only [convectionForm,Submodule.coe_neg,PiLp.neg_apply,inner_neg_left,
      Finset.sum_neg_distrib]
  rw [he,hv,abs_neg]
  exact hp z

theorem Dominated.growth (hp : Dominated dom k M P) (hh : 0 < h)
    (hQ : Growth k ν C (state dom Q)) :
    Growth k ν (2 * h⁻¹ * M + C) (state dom (h⁻¹ • P + Q)) := by
  intro z
  have he : state dom (h⁻¹ • P + Q) = h⁻¹ • state dom P + state dom Q := by
    rw [state,Prod.fst_add,Prod.smul_fst,map_add,map_smul]
    rfl
  have hv : convectionForm k z z (h⁻¹ • state dom P) =
      h⁻¹ * convectionForm k z z (state dom P) := by
    simp only [convectionForm,Submodule.coe_smul,PiLp.smul_apply,real_inner_smul_left,
      ← Finset.mul_sum,mul_neg]
  rw [he,convectionForm_add_right,hv]
  have hb := mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hp z)) (inv_nonneg.mpr hh.le)
  linarith only [hb,hQ z]

end Bounded
end SingleControl.UniformReturn
