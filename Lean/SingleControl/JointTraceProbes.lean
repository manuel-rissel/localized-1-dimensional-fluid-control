module
public import SingleControl.InteriorBridgePoints
public import Planar.InteriorProof.WallExtension

/-! # Joint annihilators of point values and the tangential wall trace -/
@[expose] public noncomputable section
namespace SingleControl.InteriorBridge.Joint
open Metric Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar.Interior Planar.Interior.Tests
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ D : Set Plane} {ι : Type} {x : ι → Plane} {r : ℝ}

variable {dom : Domain Ω Γ} {G : WallGeometry Ω} {K : Scalar Ω →L[ℝ] WallL2}
  (P : Probes dom x r) (L : ((ι → Plane) × WallL2) →L[ℝ] ℝ)

def combined (K : Scalar Ω →L[ℝ] WallL2) : Scalar Ω :=
  (InnerProductSpace.toDual ℝ (Scalar Ω)).symm (L.comp (P.A.prod K))

theorem dual_eq (z : Scalar Ω) : ⟪combined P L K,z⟫_ℝ = L (P.A z,K z) := by
  rw [combined,InnerProductSpace.toDual_symm_apply]
  rfl

variable (hk : WallTraceExtension G K)
include hk
theorem laplace {v : Plane → ℝ} (hv : ContDiff ℝ ∞ v)
    (hc : HasCompactSupport v) (hs : tsupport v ⊆ Ω)
    (hh : ∀ y ∈ holes x r, planarLap v y = 0) :
    (∫ z in Ω, combined P L K z * planarLap v z) = L ((fun i => Extension.field v (x i)),0) := by
  have hw (t : Plane) (ht : t ∈ frontier Ω) : v t = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => ht.2 (dom.isOpen.interior_eq.symm ▸ hs h)
  have hm : MemLp (planarLap v) 2 (volume.restrict Ω) :=
    (planarLap_smooth hv).continuous.memLp_of_hasCompactSupport
      (hc.of_isClosed_subset (isClosed_tsupport _) (planarLap_support v))
  have hr := laplace_reconstruction dom hv hw hm.coeFn_toLp
  rw [← P.agree hv hh hr,← hk.compact_zero dom.isOpen hv hs hm.coeFn_toLp,← dual_eq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hm.coeFn_toLp] with z hz
  rw [Real.inner_apply,hz]

theorem zero_off
    {v : Plane → ℝ} (hv : ContDiff ℝ ∞ v) (hc : HasCompactSupport v)
    (hs : tsupport v ⊆ Ω \ holes x r) (hr : 0 < r) :
    (∫ z in Ω, combined P L K z * planarLap v z) = 0 := by
  have hh (z : Plane) (hz : z ∈ holes x r) : z ∉ tsupport v := fun ht => (hs ht).2 hz
  rw [laplace P L hk hv hc (hs.trans sdiff_subset) (fun y hy =>
    image_eq_zero_of_notMem_tsupport (fun he => hh y hy (planarLap_support v he)))]
  have he : (fun i => Extension.field v (x i)) = 0 := by
    funext i
    have hx : x i ∈ holes x r := mem_iUnion.mpr ⟨i,mem_closedBall_self hr.le⟩
    simp [Extension.field,fderiv_of_notMem_tsupport ℝ (hh _ hx)]
  rw [he]; exact map_zero L

variable [Fintype ι]
include P in
theorem vanish (hD : IsOpen D) (hsub : D ⊆ Ω) (h : Excise Ω D x r)
    (hL : ∀ u : tests dom D, L ((fun i => field u (x i)),K (curl Ω u.val)) = 0)
    {v : Plane → ℝ} (hv : ContDiff ℝ ∞ v) (hc : HasCompactSupport v)
    (hs : tsupport v ⊆ Ω) (hh : ∀ y ∈ holes x r, planarLap v y = 0) :
    L ((fun i => Extension.field v (x i)),0) = 0 := by
  have hΩ : holes x r ⊆ Ω := by
    intro z hz
    obtain ⟨i,hi⟩ := mem_iUnion.mp hz
    exact h.inside i (closedBall_subset_closedBall (by linarith [h.pos] : r ≤ 3*r) hi)
  have horth (u : tests dom (D \ holes x r)) : ⟪combined P L K,curl Ω u.val⟫_ℝ = 0 := by
    have ht (z : Plane) (hz : z ∈ holes x r) : planarLap (stream u) z = 0 :=
      (laplacian u z (hΩ hz)).trans (image_eq_zero_of_notMem_tsupport
        (fun hs => (support u hs).2 hz))
    have he := P.agree (z := curl Ω u.val) (smooth u) ht
      (by rw [reconstruction_curl]; exact velocity_ae u)
    obtain ⟨hf,hm⟩ := (tests_iff dom _).mp u.property
    let w : tests dom D := ⟨u.val,(tests_iff dom _).mpr ⟨patchTests_mono sdiff_subset hf,hm⟩⟩
    have heq : velocity w =ᵐ[volume.restrict Ω] velocity u :=
      (velocity_ae w).symm.trans (velocity_ae u)
    have hp : (fun i => field w (x i)) = fun i => Extension.field (stream u) (x i) := by
      funext i
      change field w (x i) = field u (x i)
      have hx : x i ∈ Ω := hΩ (mem_iUnion.mpr ⟨i,mem_closedBall_self h.pos.le⟩)
      rw [field_eq,field_eq,Measure.eqOn_open_of_ae_eq heq dom.isOpen
        (velocity_smooth w).continuous.continuousOn (velocity_smooth u).continuous.continuousOn hx]
    rw [dual_eq,he,← hp]; exact hL w
  let _ := dom.simplyConnected
  have hp : IsPreconnected Ω := isPreconnected_iff_preconnectedSpace.mpr inferInstance
  have ho : IsOpen (Ω \ holes x r) := dom.isOpen.sdiff holes_closed
  obtain ⟨p,hrp,he⟩ := punctured_polynomial dom ho (h.connected hp)
    sdiff_subset (hD.sdiff holes_closed) (fun _ hz => ⟨hsub hz.1,hz.2⟩) h.remaining horth
    (fun _ h₁ h₂ h₃ => zero_off P L hk h₁ h₂ h₃ h.pos)
  rw [← laplace P L hk hv hc hs hh]
  calc
    _ = ∫ z in Ω, p.eval z * planarLap v z := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem dom.isOpen.measurableSet,
        ae_restrict_of_ae ((ae_restrict_iff' ho.measurableSet).mp he)] with z hz he'
      by_cases ht : z ∈ holes x r
      · simp [hh z ht]
      · rw [he' ⟨hz,ht⟩]
    _ = 0 := by rw [four_lap_on_domain p hv hc hs,hrp,mul_zero,zero_mul]

end SingleControl.InteriorBridge.Joint

