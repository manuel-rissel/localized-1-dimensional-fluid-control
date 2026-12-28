module
public import Boundary.CurlPath

/-!
# The vorticity trace on a free interval

The Dirichlet graph gives integration by parts against ambient tests,
including those meeting the wall. Translation to physical time then
gives the homogeneous trace. The inverse curl provides a velocity jet
at every time, with the value fixed by continuity.
-/

@[expose] public noncomputable section

variable [spatialPair : LocalizedBoundary.GatePair]

namespace LocalizedBoundary
open Set Spatial MeasureTheory
open scoped InnerProductSpace

variable {Ω Γ : Set Plane} {ν T d : ℝ}

/-- The gradient of the zero extension encodes a homogeneous trace
on the entire boundary, independently of the chosen control arc. -/
theorem Spatial.DirichletGraph.vorticityTrace {z : Scalar Ω} {G : H Ω}
    (hg : DirichletGraph z G) (c : Chart Ω Γ) :
    VorticityTrace c 0 z (fun i => component Ω i G) := by
  intro i q hq hk
  let e : Plane → Vec := fun _ => unit i
  have he := hg.zeroTrace (q • e) (hq.smul contDiff_const) hk.smul_right
  have hd (x : Plane) (j : Fin 2) :
      fderiv ℝ (q • e) x (axis j) = fderiv ℝ q x (axis j) • unit i :=
    congrArg (fun L : Plane →L[ℝ] Vec => L (axis j))
      ((hq.differentiable (by simp) x).hasFDerivAt.smul_const (unit i)).fderiv
  have hv (x : Plane) : divergence (q • e) x = fderiv ℝ q x (axis i) := by
    simp [divergence,hd,unit]
  have h₁ : MemLp (fun x => fderiv ℝ q x (axis i)) 2 (volume.restrict Ω) :=
    ((hq.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hk.fderiv_apply ℝ (axis i))
  have h₂ : MemLp q 2 (volume.restrict Ω) := hq.continuous.memLp_of_hasCompactSupport hk
  have hi : Integrable (fun x => z x * fderiv ℝ q x (axis i)) (volume.restrict Ω) :=
    (Lp.memLp z).integrable_mul h₁
  have hj : Integrable (fun x => component Ω i G x * q x) (volume.restrict Ω) :=
    (Lp.memLp (component Ω i G)).integrable_mul h₂
  simp only [zero_mul,mul_zero,integral_zero]
  rw [integral_add hi hj,add_comm,add_eq_zero_iff_eq_neg]
  simp only [hv] at he
  refine Eq.trans (integral_congr_ae ?_) he
  filter_upwards [component_ae Ω i G] with x hx
  simp [hx,e,unit,real_inner_smul_left,EuclideanSpace.inner_single_left,mul_comm]

namespace CurlPath

omit spatialPair in
theorem recover {x : H Ω} {F : ℝ → H Ω} {a : EnergyVelocity Ω ν T x F}
    (p : CurlPath a) (h : Domain Ω Γ) (t : ℝ) (ht : t ∈ Icc 0 T) :
    val Ω (reconstruction h.curl_bijective (p.z t)) = a.U t := by
  obtain ⟨v,hv⟩ := p.strong t ht
  rw [← p.value t ht v hv,reconstruction_curl,hv]

theorem regular {z : X Ω} {F : ℝ → H Ω}
    {a : EnergyVelocity Ω ν d (val Ω z) (fun t => F (T-d+t))}
    (p : CurlPath a) (h : Domain Ω Γ) (c : Chart Ω Γ) (hd : 0 ≤ d) :
    a.CurlRegular c := by
  let s := fun t => t-(T-d)
  let v := fun t => reconstruction h.curl_bijective (p.z (s t))
  have hm : MapsTo s (Icc (T-d) T) (Icc 0 d) := by
    rintro t ⟨h₁,h₂⟩
    exact ⟨sub_nonneg.mpr h₁,by unfold s; linarith⟩
  have hμ : MeasurePreserving s (volume.restrict (Icc (T-d) T))
      (volume.restrict (Icc 0 d)) := by
    have he : s ⁻¹' Icc 0 d = Icc (T-d) T := by
      ext t
      simp only [mem_preimage,mem_Icc,s]
      constructor
      · rintro ⟨h₁,h₂⟩
        constructor <;> linarith
      · exact fun ht => hm ht
    rw [← he]
    exact (measurePreserving_sub_right volume (T-d)).restrict_preimage measurableSet_Icc
  refine ⟨fun t => ⟨(v t).val,(v t).property.1⟩,fun t => p.z (s t),
    fun i t => component Ω i (p.G (s t)),?_,?_,?_,?_,?_,?_⟩
  · exact fun t ht => p.recover h (s t) (hm (Ioc_subset_Icc_self ht))
  · exact fun t _ => (curl_agrees (v t) _).mpr (curl_reconstruction _ _)
  · change p.z (T-d-(T-d)) = curl Ω z
    rw [sub_self]
    exact (p.value 0 ⟨le_rfl,hd⟩ z a.initial.symm).symm
  · exact p.continuous.comp (continuous_id.sub continuous_const).continuousOn hm
  · intro i
    exact ((p.dissipation.continuousLinearMap_comp (component Ω i)).comp_measurePreserving
      hμ).mono_measure (Measure.restrict_mono_set _ Ioo_subset_Icc_self)
  · filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self
      (hμ.quasiMeasurePreserving.ae p.gradient)] with t ht
    exact ht.vorticityTrace c

end CurlPath
end LocalizedBoundary
