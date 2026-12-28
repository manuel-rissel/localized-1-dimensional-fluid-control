module
public import SingleControl.ConeTraceGreen
public import Boundary.RotationIdentity
public import Boundary.BoundedReconstruction

/-! # The vorticity flux tested against arbitrary tangent velocities -/

@[expose] public noncomputable section
namespace SingleControl.Cone.Rough
open Set LocalizedBoundary LocalizedBoundary.Spatial MeasureTheory Filter Topology
open scoped InnerProductSpace ContDiff
set_option maxHeartbeats 500000

variable {Ω Γ : Set Plane} {T K ν : ℝ}
  {h : Domain Ω Γ} {v z : X Ω} {r : ℝ → Scalar Ω} {A : ℝ → H Ω}

/-- Reconstruction is rotation of the Dirichlet Poisson gradient. -/
theorem poisson_velocity (h : Domain Ω Γ) (z : X Ω) :
    ∃ (ψ : Scalar Ω) (G : H Ω), WeakPoisson (curl Ω z) ψ G ∧
      val Ω z = turnField Ω G := by
  obtain ⟨B,_,hb⟩ := weak_poisson_compact h.isOpen h.bounded
  obtain ⟨ψ,hw⟩ := hb (curl Ω z)
  obtain ⟨Q,hQ⟩ := h2_of_smooth h.isOpen h.bounded h.smooth _ _ _ hw
  have ht : turnField Ω (Q.val 0) ∈ Solenoidal Ω := by
    rw [hQ]
    exact hw.graph.zeroTrace.tangent
  let w : X Ω := ⟨turnJet Q.val,turnJet_mem Q.property,ht⟩
  have hΔ := laplacian_ae h.isOpen Q _ (by rw [hQ]; exact hw.test)
  have hc : curl Ω w = curl Ω z := by
    apply Lp.ext
    filter_upwards [curlJet_ae Ω w.val,turnField_ae (Q.val 1),turnField_ae (Q.val 2),hΔ]
      with x hx h₁ h₂ hω
    refine hx.trans ?_
    change turnField Ω (Q.val 1) x 1 - turnField Ω (Q.val 2) x 0 = _
    rw [h₁,h₂,turn_one,turn_zero,sub_neg_eq_add,hω]
  exact ⟨ψ,_,hw,(congrArg (val Ω) (h.curl_bijective.1 hc).symm).trans
    (congrArg (turnField Ω) hQ)⟩

theorem poisson_pair {ψ : Scalar Ω} {G : H Ω} (h : Domain Ω Γ)
    (hg : DirichletGraph ψ G) (v : X Ω) :
    ⟪turnField Ω G,val Ω v⟫_ℝ = -⟪ψ,curl Ω v⟫_ℝ := by
  obtain ⟨_,_,hw,he⟩ := poisson_velocity h v
  rw [he,turnField_inner]
  exact hg.energy_test hw

/-- The weak scalar differential equation determines the velocity
increments without any differentiability in time of the solution. -/
theorem flux_velocity (h : Domain Ω Γ) (ha : MemLp A 2 (time T))
    (hf : WeakFlux T r A) {t : ℝ} (ht : t ∈ Icc 0 T) (z : X Ω) :
    ⟪val Ω z,val Ω (reconstruction h.curl_bijective (r t))⟫_ℝ =
      ⟪val Ω z,val Ω (reconstruction h.curl_bijective (r 0))⟫_ℝ +
        ∫ s in (0:ℝ)..t, -⟪val Ω z,turnField Ω (A s)⟫_ℝ := by
  obtain ⟨ψ,G,hw,he⟩ := poisson_velocity h z
  have hi : IntervalIntegrable A volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      (IntegrableOn.mono_set (ha.integrable (by norm_num)) (Icc_subset_Icc le_rfl ht.2))
  have hc : (∫ s in (0:ℝ)..t, ⟪G,A s⟫_ℝ) = ⟪G, ∫ s in (0:ℝ)..t, A s⟫_ℝ :=
    (innerSL ℝ G).intervalIntegral_comp_comm hi
  simp only [he,poisson_pair h hw.graph,turnField_inner,curl_reconstruction,
    intervalIntegral.integral_neg,hc,← hf.graph hw.graph ht,inner_sub_right]
  ring
end SingleControl.Cone.Rough
