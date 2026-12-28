module
public import Boundary.CurlPath
public import Boundary.ScalarTests
public import Boundary.CurlBoundLimit
public import Boundary.CurlIncrement

/-!
# Recovering a continuous vorticity path

The velocity is continuous in L², while its jet is initially given only
almost everywhere in time. A single velocity mode has an H¹ representative
at every time. Applying the curl increment to this projection identifies
the scalar coefficients at every time, including the endpoints. Strong
scalar continuity then supplies the full path.
-/

@[expose] public noncomputable section
namespace LocalizedBoundary.EnergyVelocity
open Set Spatial MeasureTheory
open scoped InnerProductSpace

variable {Ω Γ : Set Plane} {ν T : ℝ} {x : X Ω} {F : ℝ → H Ω}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)

private theorem projected_curl (a : EnergyVelocity Ω ν T (val Ω x) F)
    (h : Domain Ω Γ) (m : DirichletModes Ω) {K : ℝ} (l : VelocityInterpolation Ω K)
    (G : ℝ → H Ω) (hg : ∀ᵐ r ∂τ, DirichletGraph (curl Ω (a.w r)) (G r))
    (i : m.ι) (t : ℝ) (ht : t ∈ Icc 0 T) :
    (-Real.sqrt (m.l i)) * ⟪(m.velocity i).val,a.U t⟫_ℝ = ⟪m.e i,curl Ω x⟫_ℝ +
      ∫ r in (0:ℝ)..t, ⟪m.G i,curlFlux ν (a.w r) (G r) (F r)⟫_ℝ := by
  let v := ⟪(m.velocity i).val,a.U t⟫_ℝ • h.modeJet m i
  have hv : ⟪(m.velocity i).val,val Ω v⟫_ℝ = ⟪(m.velocity i).val,a.U t⟫_ℝ := by
    have hn : ‖(m.velocity i).val‖ = 1 := m.velocity_orthonormal.norm_eq_one i
    unfold v
    rw [map_smul,h.modeJet_val,real_inner_smul_right,
      real_inner_self_eq_norm_sq,hn,one_pow,mul_one]
  rw [← hv,← h.curl_coeff m i v]
  apply h.curl_increment m l ν a.w F G x hg i v t ht
  rw [hv]
  simpa only [h.modeJet_val] using a.equation l t ht (h.modeJet m i)

/-- Finite gradient and flux energy suffice to identify a strong
vorticity path for the given variational velocity. -/
theorem curl_path (a : EnergyVelocity Ω ν T (val Ω x) F) (h : Domain Ω Γ)
    (m : DirichletModes Ω) (hT : 0 ≤ T) (G : ℝ → H Ω) (hG : MemLp G 2 τ)
    (hg : ∀ᵐ t ∂τ, DirichletGraph (curl Ω (a.w t)) (G t))
    (ha : MemLp (fun t => curlFlux ν (a.w t) (G t) (F t)) 2 τ) :
    Nonempty (CurlPath a) := by
  obtain ⟨K,⟨l⟩⟩ := h.velocity_interpolation
  let A := fun t => curlFlux ν (a.w t) (G t) (F t)
  have hm (i : m.ι) : ∀ᵐ t ∂τ, ⟪m.e i,curl Ω (a.w t)⟫_ℝ =
      ⟪m.e i,curl Ω x⟫_ℝ + ∫ r in (0:ℝ)..t, ⟪m.G i,A r⟫_ℝ := by
    filter_upwards [a.agrees,ae_restrict_mem measurableSet_Icc] with t hv ht
    rw [h.curl_coeff m i (a.w t),← hv]
    exact a.projected_curl h m l G hg i t ht
  obtain ⟨z,hz,h₀,he,hmodes,_⟩ := scalar_continuity m h.isOpen (curl Ω x)
    (fun t => curl Ω (a.w t)) G A hT hG ha hg hm
  have hv (t : ℝ) (ht : t ∈ Icc 0 T) :
      val Ω (reconstruction h.curl_bijective (z t)) = a.U t := by
    apply h.curl_value m (a.tangent t ht)
    intro i
    exact (hmodes t ht i).trans (a.projected_curl h m l G hg i t ht).symm
  refine ⟨⟨z,G,hz,?_,fun t ht => ⟨_,hv t ht⟩,he,?_,hG,ha,?_⟩⟩
  · intro t ht v hval
    rw [val_injective h.isOpen (hval.trans (hv t ht).symm),curl_reconstruction]
  · filter_upwards [he,hg] with t ht hh
    rwa [ht]
  · apply weakFlux_of_modes m z A ha
    intro t ht i
    rw [h₀]
    exact hmodes t ht i

end LocalizedBoundary.EnergyVelocity
