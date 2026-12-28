module
public import SingleControl.InteriorBridgeHoles

/-! # A dual condition for simultaneous point evaluation -/

@[expose] public noncomputable section
namespace SingleControl.InteriorBridge
open Metric Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar.Interior Planar.Interior.Tests
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ D : Set Plane} {ι : Type} {x : ι → Plane} {r : ℝ}

/-- Finite lists of ball averages, representing evaluations on streams
harmonic throughout every removed ball. -/
structure Probes (dom : Domain Ω Γ) (x : ι → Plane) (r : ℝ) where
  A : Scalar Ω →L[ℝ] (ι → Plane)
  agree : ∀ {v : Plane → ℝ} {z : Scalar Ω}, ContDiff ℝ ∞ v →
    (∀ y ∈ holes x r, planarLap v y = 0) →
    ⇑(val Ω (reconstruction dom.curl_bijective z)) =ᵐ[volume.restrict Ω] turn ∘ gradient v →
    A z = fun i => Extension.field v (x i)

theorem probes (dom : Domain Ω Γ) (h : Excise Ω D x r) : Nonempty (Probes dom x r) := by
  have hb (i : ι) : closedBall (x i) r ⊆ Ω :=
    (closedBall_subset_closedBall (by linarith [h.pos] : r ≤ 3*r)).trans (h.inside i)
  choose A hA using fun i => averaged_field dom h.pos (hb i)
  refine ⟨ContinuousLinearMap.pi A,?_⟩
  intro v z hv hl he
  exact funext fun i => hA i hv (fun y hy => hl y (mem_iUnion.mpr ⟨i,hy⟩)) he

variable {dom : Domain Ω Γ} (P : Probes dom x r) (L : (ι → Plane) →L[ℝ] ℝ)

def Probes.dual : Scalar Ω := (InnerProductSpace.toDual ℝ (Scalar Ω)).symm (L.comp P.A)

theorem Probes.dual_eq (z : Scalar Ω) : ⟪P.dual L,z⟫_ℝ = L (P.A z) := by
  rw [dual,InnerProductSpace.toDual_symm_apply]
  rfl

theorem Probes.laplace {v : Plane → ℝ} (hv : ContDiff ℝ ∞ v)
    (hc : HasCompactSupport v) (hs : tsupport v ⊆ Ω)
    (hh : ∀ y ∈ holes x r, planarLap v y = 0) :
    (∫ z in Ω, P.dual L z * planarLap v z) = L (fun i => Extension.field v (x i)) := by
  have hw (t : Plane) (ht : t ∈ frontier Ω) : v t = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => ht.2 (dom.isOpen.interior_eq.symm ▸ hs h)
  have hm : MemLp (planarLap v) 2 (volume.restrict Ω) :=
    (planarLap_smooth hv).continuous.memLp_of_hasCompactSupport
      (hc.of_isClosed_subset (isClosed_tsupport _) (planarLap_support v))
  have hr := laplace_reconstruction dom hv hw hm.coeFn_toLp
  rw [← P.agree hv hh hr,← P.dual_eq L,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hm.coeFn_toLp] with z hz
  rw [Real.inner_apply,hz]

theorem Probes.zero_off
    {v : Plane → ℝ} (hv : ContDiff ℝ ∞ v) (hc : HasCompactSupport v)
    (hs : tsupport v ⊆ Ω \ holes x r) (hr : 0 < r) :
    (∫ z in Ω, P.dual L z * planarLap v z) = 0 := by
  have hh (z : Plane) (hz : z ∈ holes x r) : z ∉ tsupport v := fun ht => (hs ht).2 hz
  rw [P.laplace L hv hc (hs.trans sdiff_subset) (fun y hy =>
    image_eq_zero_of_notMem_tsupport (fun he => hh y hy (planarLap_support v he)))]
  have he : (fun i => Extension.field v (x i)) = 0 := by
    funext i
    have hx : x i ∈ holes x r := mem_iUnion.mpr ⟨i,mem_closedBall_self hr.le⟩
    simp [Extension.field,fderiv_of_notMem_tsupport ℝ (hh _ hx)]
  rw [he,map_zero]

variable [Fintype ι]
include P in
theorem Probes.vanish (hD : IsOpen D) (hsub : D ⊆ Ω) (h : Excise Ω D x r)
    (hL : ∀ u : tests dom D, L (fun i => field u (x i)) = 0)
    {v : Plane → ℝ} (hv : ContDiff ℝ ∞ v) (hc : HasCompactSupport v)
    (hs : tsupport v ⊆ Ω) (hh : ∀ y ∈ holes x r, planarLap v y = 0) :
    L (fun i => Extension.field v (x i)) = 0 := by
  have hΩ : holes x r ⊆ Ω := by
    intro z hz
    obtain ⟨i,hi⟩ := mem_iUnion.mp hz
    exact h.inside i (closedBall_subset_closedBall (by linarith [h.pos] : r ≤ 3*r) hi)
  have horth (u : tests dom (D \ holes x r)) : ⟪P.dual L,curl Ω u.val⟫_ℝ = 0 := by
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
    rw [P.dual_eq,he,← hp,hL w]
  let _ := dom.simplyConnected
  have hp : IsPreconnected Ω := isPreconnected_iff_preconnectedSpace.mpr inferInstance
  have ho : IsOpen (Ω \ holes x r) := dom.isOpen.sdiff holes_closed
  obtain ⟨p,hrp,he⟩ := punctured_polynomial dom ho (h.connected hp)
    sdiff_subset (hD.sdiff holes_closed) (fun _ hz => ⟨hsub hz.1,hz.2⟩) h.remaining horth
    (fun _ h₁ h₂ h₃ => P.zero_off L h₁ h₂ h₃ h.pos)
  rw [← P.laplace L hv hc hs hh]
  calc
    _ = ∫ z in Ω, p.eval z * planarLap v z := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem dom.isOpen.measurableSet,
        ae_restrict_of_ae ((ae_restrict_iff' ho.measurableSet).mp he)] with z hz he'
      by_cases ht : z ∈ holes x r
      · simp [hh z ht]
      · rw [he' ⟨hz,ht⟩]
    _ = 0 := by rw [four_lap_on_domain p hv hc hs,hrp,mul_zero,zero_mul]

end SingleControl.InteriorBridge
