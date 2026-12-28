module
public import Boundary.CurlFlux
public import Boundary.Balance

/-!
# Integrated vorticity equations

Test the velocity equation with one rotated gradient. The curl
normalization is constant in time, so the projected equation passes
directly to vorticity increments. The gradient of the vorticity is
needed only almost everywhere in time.
-/

@[expose] public noncomputable section
namespace LocalizedBoundary
open Set Spatial MeasureTheory
open scoped InnerProductSpace

variable {Ω Γ : Set Plane} {K T : ℝ}

theorem Domain.curl_increment (h : Domain Ω Γ) (m : DirichletModes Ω)
    (l : VelocityInterpolation Ω K) (ν : ℝ) (u : ℝ → X Ω) (F G : ℝ → H Ω) (x : X Ω)
    (hg : ∀ᵐ r ∂volume.restrict (Icc (0:ℝ) T), DirichletGraph (curl Ω (u r)) (G r))
    (i : m.ι) (v : X Ω) (t : ℝ) (ht : t ∈ Icc 0 T)
    (he : ⟪(m.velocity i).val,val Ω v⟫_ℝ = ⟪(m.velocity i).val,val Ω x⟫_ℝ +
      ∫ r in (0:ℝ)..t, velocityRHS l ν F u r (h.modeJet m i)) :
    ⟪m.e i,curl Ω v⟫_ℝ = ⟪m.e i,curl Ω x⟫_ℝ +
      ∫ r in (0:ℝ)..t, ⟪m.G i,curlFlux ν (u r) (G r) (F r)⟫_ℝ := by
  rw [h.curl_coeff m i v,h.curl_coeff m i x,he,mul_add,← intervalIntegral.integral_const_mul]
  congr 1
  apply intervalIntegral.integral_congr_ae_restrict
  have hs : uIoc 0 t ⊆ Icc 0 T := by
    rw [uIoc_of_le ht.1]
    exact Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
  filter_upwards [hg.filter_mono (ae_mono (Measure.restrict_mono_set _ hs))] with r hr
  exact (h.mode_flux m l ν u F r hr i).symm

end LocalizedBoundary
