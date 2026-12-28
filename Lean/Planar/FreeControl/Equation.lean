module

public import Planar.FreeControl.Weak

/-! # The vorticity equation with an affine correction -/

@[expose] public noncomputable section
namespace Planar.FreeControl
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane}
set_option maxHeartbeats 1500000

variable {dom : Domain Ω Γ} {ν T Δ s b t d : ℝ} {F G : ℝ → H Ω} {x : H Ω}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)
local notation "μΩ" => volume.restrict Ω
variable {z y : ℝ → Scalar Ω} {W V A B : ℝ → H Ω} {f a : ℝ → ℝ}
  {z₀ y₀ : Scalar Ω} {M R K C : ℝ}
variable {L P : ℝ → Scalar Ω →L[ℝ] H Ω}

/-- Reduced flux in (A.6). The fixed part F is a divergence-form load.
The velocity in the quadratic term comes from the zero-trace remainder. -/
def reducedFlux (dom : Domain Ω Γ) (ν : ℝ) (L : ℝ → Scalar Ω →L[ℝ] H Ω)
    (F : ℝ → H Ω) (z : ℝ → Scalar Ω) (W : ℝ → H Ω) (t : ℝ) : H Ω :=
  advect (reconstruction dom.curl_bijective (z t)) (z t) -
    ν • W t + (F t + L t (z t))

structure Reduced (dom : Domain Ω Γ) (ν T : ℝ) (L : ℝ → Scalar Ω →L[ℝ] H Ω)
    (F : ℝ → H Ω) (z₀ : Scalar Ω) (z : ℝ → Scalar Ω) (W : ℝ → H Ω) : Prop where
  initial : z 0 = z₀
  path : FluxPath T z W (reducedFlux dom ν L F z W)

theorem turn_inv (u : H Ω) : turnField Ω (-turnField Ω u) = u := by
  rw [map_neg]
  apply Lp.ext
  filter_upwards [Lp.coeFn_neg (turnField Ω (turnField Ω u)),turnField_ae (turnField Ω u),
    turnField_ae u] with x h₁ h₂ h₃
  rw [h₁,Pi.neg_apply,h₂,h₃]
  ext i
  fin_cases i <;> simp

/-- A smooth boundary velocity need not come from a fixed collection
of profiles. After removing the scalar boundary trace its contributions
can be placed in a continuous family of bounded linear maps. -/
theorem exists_reduced (dom : Domain Ω Γ) (hν : 0 < ν) (hT : 0 < T)
    (hL : ContinuousOn L (Icc 0 T)) (hf : MemLp F 2 τ) (z₀ : Scalar Ω) :
    ∃ z W, Reduced dom ν T L F z₀ z W := by
  let Q := -(turnField Ω)
  let G (t : ℝ) := Q (F t)
  have hg : MemLp G 2 τ := Q.comp_memLp' hf
  let J (t : ℝ) := L (projIcc 0 T hT.le t)
  have hj : Continuous J := hL.comp_continuous
    (continuous_subtype_val.comp continuous_projIcc) (fun t => (projIcc 0 T hT.le t).property)
  let d : Feedback Ω Unit :=
    { b := fun _ _ => 0
      L := fun _ t => Q.comp (J t)
      cb := continuous_const
      cL := continuous_const.clm_comp (hj.comp continuous_snd) }
  let x := reconstruction dom.curl_bijective z₀
  obtain ⟨u,_,hu⟩ := d.solve dom hν hT x G hg
  obtain ⟨a,p,hp⟩ := hu ()
  have hz : p.z 0 = z₀ := by
    rw [← p.value 0 (left_mem_Icc.mpr hT.le) x a.initial.symm]
    exact curl_reconstruction _ _
  have he : (fun t => curlFlux ν (a.w t) (p.G t) (d.input hT G () (u ()) t)) =ᵐ[τ]
      reducedFlux dom ν L F p.z p.G := by
    filter_upwards [p.agrees,ae_restrict_mem measurableSet_Icc] with t ht ht'
    have hl : J t = L t := by rw [show J t = L (projIcc 0 T hT.le t) from rfl,projIcc_of_mem _ ht']
    have hq : d.input hT G () (u ()) t = Q (F t + L t (p.z t)) := by
      rw [Feedback.input,Feedback.correction,projIcc_of_mem _ ht',← hp ⟨t,ht'⟩]
      change Q (F t) + (0 + Q (J t (p.z t))) = _
      rw [hl,zero_add,map_add]
    rw [reducedFlux,curlFlux,hq,show ∀ v, Q v = -turnField Ω v from fun _ => rfl,
      turn_inv,ht,reconstruction_curl]
  exact ⟨p.z,p.G,hz,p.continuous,p.gradient,p.dissipation,p.flux.ae_eq he,
    p.equation.congr_flux he⟩

end Planar.FreeControl
