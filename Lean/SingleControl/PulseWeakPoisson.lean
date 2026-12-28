module

public import SingleControl.PulseSobolev

/-!
# The Dirichlet operator on all square-integrable data

For arbitrary L² data, the negative Gram operator of the curl inverse
is the weak Dirichlet inverse of the Laplacian. The gradient of the
weak solution is the inverse rotation of the reconstructed velocity.
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Cartesian
open Set MeasureTheory
open LocalizedBoundary LocalizedBoundary.Spatial
open scoped InnerProductSpace

variable {Ω Γ : Set Plane} (dom : Domain Ω Γ)

theorem recover_weak {z ψ : Scalar Ω} {G : H Ω} (hw : WeakPoisson z ψ G) :
    recover dom z = turnField Ω G := by
  obtain ⟨Q,hQ⟩ := h2_of_smooth dom.isOpen dom.bounded dom.smooth _ _ _ hw
  have ht : turnField Ω (Q.val 0) ∈ Solenoidal Ω := by
    rw [hQ]
    exact hw.graph.zeroTrace.tangent
  let v : X Ω := ⟨turnJet Q.val,turnJet_mem Q.property,ht⟩
  have hΔ := laplacian_ae dom.isOpen Q z (by rw [hQ]; exact hw.test)
  have hcurl : curl Ω v = z := by
    apply Lp.ext
    filter_upwards [curlJet_ae Ω v.val,turnField_ae (Q.val 1),turnField_ae (Q.val 2),hΔ]
      with x hx h₁ h₂ hω
    refine hx.trans ?_
    change turnField Ω (Q.val 1) x 1 - turnField Ω (Q.val 2) x 0 = _
    rw [h₁,h₂,turn_one,turn_zero,sub_neg_eq_add,hω]
  change val Ω (reconstruction dom.curl_bijective z) = _
  rw [← hcurl,reconstruction_curl,← hQ]
  rfl

theorem potential_weak (z : Scalar Ω) :
    ∃ G : H Ω, WeakPoisson z (potentialMap dom z) G ∧ recover dom z = turnField Ω G := by
  obtain ⟨B,_,hb⟩ := weak_poisson_compact dom.isOpen dom.bounded
  obtain ⟨ψ,hψ⟩ := hb z
  have hu := recover_weak dom hψ
  refine ⟨B z,?_,hu⟩
  have he : potentialMap dom z = ψ := by
    apply ext_inner_right ℝ
    intro v
    obtain ⟨φ,hφ⟩ := hb v
    rw [potential_pairing,hu,recover_weak dom hφ,turnField_inner,
      hψ.graph.energy_test hφ,neg_neg]
  rwa [he]

theorem recover_fourth :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z : Scalar Ω,
      IntegrableOn (fun x => ‖recover dom z x‖^4) Ω ∧
      √(∫ x in Ω, ‖recover dom z x‖^4) ≤ B * ‖z‖^2 := by
  obtain ⟨K,⟨l⟩⟩ := dom.velocity_interpolation
  refine ⟨K * ‖recover dom‖,mul_nonneg l.nonneg (norm_nonneg _),fun z => ?_⟩
  let v := reconstruction dom.curl_bijective z
  refine ⟨l.integrable v,(Real.sqrt_le_sqrt (l.estimate v)).trans ?_⟩
  have hk := l.nonneg
  rw [Real.sqrt_sq (by positivity)]
  change K * ‖recover dom z‖ * ‖curl Ω (reconstruction dom.curl_bijective z)‖ ≤ _
  rw [curl_reconstruction,sq,← mul_assoc,mul_assoc K ‖recover dom‖]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ((recover dom).le_opNorm z) hk) (norm_nonneg _)

end SingleControl.Pulse.Cartesian
