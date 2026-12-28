module

public import Planar.InteriorProof.WallLaplacian
public import Planar.Concentration

/-!
# The linear trace restriction in Section 6.2

A continuous unrestricted trace on scalar loads has a weakly harmonic
adjoint. Localizing the loads therefore preserves the trace closure, by
unique continuation. Restricting by four further moments then costs
only finite codimension.
-/

@[expose] public noncomputable section
namespace Planar.Interior
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology ContDiff InnerProductSpace

variable {Ω Γ D : Set Plane}

abbrev WallL2 := Lp ℝ 2 angularMeasure

def WallGeometry.normalDerivative (G : WallGeometry Ω) (v : Plane → ℝ) (t : WallParameter) :=
  Transit.dot (deriv G.γ t.val) (Extension.field v (G.γ t.val)) / G.speed t

/-- The full linear trace agrees with pointwise evaluation on every
smooth zero-Dirichlet potential. -/
def WallTraceExtension (G : WallGeometry Ω) (K : Scalar Ω →L[ℝ] WallL2) : Prop :=
  ∀ {z : Scalar Ω} {v : Plane → ℝ}, ContDiff ℝ ∞ v → (∀ x ∈ frontier Ω, v x = 0) →
    ⇑z =ᵐ[volume.restrict Ω] planarLap v →
    ⇑(K z) =ᵐ[angularMeasure] G.normalDerivative v

variable {G : WallGeometry Ω} {K : Scalar Ω →L[ℝ] WallL2}

theorem WallTraceExtension.compact_zero (hk : WallTraceExtension G K) (ho : IsOpen Ω)
    {z : Scalar Ω} {v : Plane → ℝ} (hv : ContDiff ℝ ∞ v)
    (hs : tsupport v ⊆ Ω) (hz : ⇑z =ᵐ[volume.restrict Ω] planarLap v) : K z = 0 := by
  have h (x : Plane) (hx : x ∈ frontier Ω) : x ∉ tsupport v :=
    fun he => hx.2 (ho.interior_eq.symm ▸ hs he)
  apply Lp.ext
  filter_upwards [hk hv (fun x hx => image_eq_zero_of_notMem_tsupport (h x hx)) hz,
    Lp.coeFn_zero ℝ 2 angularMeasure] with t ht hz'
  rw [ht,hz',WallGeometry.normalDerivative]
  simp [Extension.field, fderiv_of_notMem_tsupport ℝ (h _ (G.onWall _)),Transit.dot]

theorem weakHarmonic_of_orthogonal (ho : IsOpen Ω) (y : Scalar Ω)
    (hy : ∀ {z : Scalar Ω} {v : Plane → ℝ}, ContDiff ℝ ∞ v → HasCompactSupport v →
      tsupport v ⊆ Ω → ⇑z =ᵐ[volume.restrict Ω] planarLap v → ⟪y,z⟫_ℝ = 0) :
    WeakHarmonic Ω (Ω.indicator ⇑y) := by
  intro v hv hc hs
  rw [coordinate_eq_planarLap]
  have hm : MemLp (planarLap v) 2 (volume.restrict Ω) :=
    (planarLap_smooth hv).continuous.memLp_of_hasCompactSupport
      (hc.of_isClosed_subset (isClosed_tsupport _) (planarLap_support v))
  have h := hy hv hc hs hm.coeFn_toLp
  rw [L2.inner_def] at h
  simp_rw [← Set.indicator_mul_left Ω (⇑y) (planarLap v)]
  rw [integral_indicator ho.measurableSet]
  refine Eq.trans (integral_congr_ae ?_) h
  filter_upwards [hm.coeFn_toLp] with x hx
  rw [Real.inner_apply,hx,mul_comm]

theorem scalar_zero_of_harmonic (dom : Domain Ω Γ) (hD : IsOpen D) (hne : D.Nonempty)
    (hsub : D ⊆ Ω) {y : Scalar Ω} (hh : WeakHarmonic Ω (Ω.indicator ⇑y))
    (hz : ∀ᵐ x ∂volume.restrict Ω, x ∈ D → y x = 0) : y = 0 := by
  let _ := dom.simplyConnected
  have hp : IsPreconnected Ω := isPreconnected_iff_preconnectedSpace.mpr inferInstance
  let : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.mpr
    ((measure_mono subset_closure).trans_lt dom.bounded.isCompact_closure.measure_lt_top).ne
  have hi : IntegrableOn (⇑y) Ω := (Lp.memLp y).integrable (by norm_num)
  have hd : ∀ᵐ x, x ∈ D → Ω.indicator ⇑y x = 0 := by
    filter_upwards [(ae_restrict_iff' dom.isOpen.measurableSet).mp hz] with x hx hxD
    rw [indicator_of_mem (hsub hxD),hx (hsub hxD) hxD]
  have hu := hh.unique (hi.integrable_indicator dom.isOpen.measurableSet).locallyIntegrable
    dom.isOpen hp hD hne hsub hd
  apply Lp.ext
  filter_upwards [ae_restrict_of_ae hu,ae_restrict_mem dom.isOpen.measurableSet,
    Lp.coeFn_zero ℝ 2 (volume.restrict Ω)] with x hx hxΩ hz'
  rw [hz',← indicator_of_mem hxΩ (⇑y),hx hxΩ]
  rfl

theorem WallTraceExtension.patch_dense (hk : WallTraceExtension G K) (dom : Domain Ω Γ)
    (hD : IsOpen D) (hne : D.Nonempty) (hsub : D ⊆ Ω) (hd : DenseRange K) :
    (K.toLinearMap.domRestrict (patchTests Ω D)).range.topologicalClosure = ⊤ := by
  rw [Submodule.topologicalClosure_eq_top_iff,Submodule.eq_bot_iff]
  intro h hh
  have hy : WeakHarmonic Ω (Ω.indicator ⇑(K.adjoint h)) := by
    apply weakHarmonic_of_orthogonal dom.isOpen
    intro z v hv _ hs hz
    rw [ContinuousLinearMap.adjoint_inner_left,hk.compact_zero dom.isOpen hv hs hz,inner_zero_right]
  have hz := scalar_zero_of_harmonic dom hD hne hsub hy (zero_from_patch_tests hD hsub _ (by
    intro z hz
    rw [ContinuousLinearMap.adjoint_inner_left]
    exact Submodule.inner_left_of_mem_orthogonal
      (show K z ∈ (K.toLinearMap.domRestrict (patchTests Ω D)).range from ⟨⟨z,hz⟩,rfl⟩) hh))
  have htop : K.range.topologicalClosure = ⊤ :=
    Submodule.dense_iff_topologicalClosure_eq_top.mp hd
  rw [Submodule.topologicalClosure_eq_top_iff, K.orthogonal_range] at htop
  have hh' : h ∈ K.adjoint.ker := hz
  rw [htop] at hh'
  exact hh'

theorem WallTraceExtension.trace_codimension (hk : WallTraceExtension G K) (dom : Domain Ω Γ)
    (hD : IsOpen D) (hne : D.Nonempty) (hsub : D ⊆ Ω) (hd : DenseRange K) :
    ∃ N : Submodule ℝ WallL2, FiniteDimensional ℝ (WallL2 ⧸ N) ∧
      N ≤ (Tests.τ (dom := dom) (D := D) G).range.topologicalClosure := by
  let C := (fourMoments dom).domRestrict (patchTests Ω D)
  let T := K.toLinearMap.domRestrict (patchTests Ω D)
  refine ⟨_,trace_finite_codimension T (0 : WallL2 →ₗ[ℝ] ℝ)
    (by rw [show T.range.topologicalClosure = ⊤ from hk.patch_dense dom hD hne hsub hd]; exact le_top)
    C,Submodule.topologicalClosure_mono ?_⟩
  rintro _ ⟨f,hf,rfl⟩
  let u := reconstruction dom.curl_bijective f.val
  have he : curl Ω u = f.val := curl_reconstruction _ _
  have hu : u ∈ tests dom D := by
    rw [tests_iff,he]
    exact ⟨f.property, hf⟩
  let w : tests dom D := ⟨u,hu⟩
  refine ⟨w,Lp.ext ((Tests.τ_ae G w).trans
    (hk (Tests.smooth w) (Tests.zero_boundary w) ?_).symm)⟩
  have hf' : ⇑f.val =ᵐ[volume.restrict Ω] Tests.ζ w := by
    rw [← he]
    exact (Tests.represents w).2.2.2.symm
  filter_upwards [hf',ae_restrict_mem dom.isOpen.measurableSet] with x hx hxΩ
  exact hx.trans (Tests.laplacian w x hxΩ).symm

end Planar.Interior
