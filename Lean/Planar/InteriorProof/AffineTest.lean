module

public import Planar.InteriorProof.Puncture
public import Planar.InteriorProof.WallLaplacian
public import Boundary.SmoothCutoff

/-!
# Local affine streams

Excise a closed ball small enough to leave a nonempty part of the
vorticity patch. A compactly supported stream can be chosen affine in
a neighbourhood of the excised ball, with any prescribed velocity.
-/
@[expose] public noncomputable section
namespace Planar.Interior
open Metric Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology ContDiff InnerProductSpace
variable {Ω Γ D : Set Plane} {x : Plane} {r R : ℝ}

theorem small_excision (ho : IsOpen Ω) (hx : x ∈ Ω) (hD : IsOpen D) (hne : D.Nonempty) :
    ∃ r R : ℝ, 0 < r ∧ r < R ∧ closedBall x R ⊆ Ω ∧ (D \ closedBall x r).Nonempty := by
  have hd : ∃ y ∈ D, y ≠ x := by
    by_cases h : x ∈ D
    · have ha : ∀ᶠ y in 𝓝[≠] x, y ∈ D := mem_nhdsWithin_of_mem_nhds (hD.mem_nhds h)
      exact (ha.and (show ∀ᶠ y in 𝓝[≠] x, y ≠ x from self_mem_nhdsWithin)).exists
    · obtain ⟨y,hy⟩ := hne
      exact ⟨y,hy,fun e => h (e ▸ hy)⟩
  obtain ⟨y,hy,he⟩ := hd
  obtain ⟨R,hR,hb⟩ := nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hx)
  obtain ⟨r,hr,hrr⟩ := exists_between (lt_min hR (dist_pos.mpr he))
  exact ⟨r,R,hr,(lt_min_iff.mp hrr).1,hb,y,hy,not_le.mpr (lt_min_iff.mp hrr).2⟩

theorem affine_test (ho : IsOpen Ω) (hr : 0 < r) (hR : r < R)
    (hb : closedBall x R ⊆ Ω) (y : Plane) :
    ∃ v : Plane → ℝ, ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ Ω ∧
      (∀ z ∈ closedBall x r, planarLap v z = 0) ∧ Extension.field v x = y := by
  let f : Plane →L[ℝ] ℝ := y.2 • ContinuousLinearMap.fst ℝ ℝ ℝ -
    y.1 • ContinuousLinearMap.snd ℝ ℝ ℝ
  obtain ⟨v,hv,hc,hs,he,_⟩ :=
    smooth_restriction (isCompact_closedBall x R) ho hb f.contDiff.contDiffOn
  have hder (z : Plane) (hz : z ∈ ball x R) : fderiv ℝ v z = f := by
    have hh : v =ᶠ[𝓝 z] ⇑f := by
      filter_upwards [isOpen_ball.mem_nhds hz] with u hu using he (ball_subset_closedBall hu)
    rw [hh.fderiv_eq,f.fderiv]
  refine ⟨v,hv,hc,hs,?_,?_⟩
  · intro z hz
    have hh : fderiv ℝ v =ᶠ[𝓝 z] (fun _ => f) := by
      filter_upwards [isOpen_ball.mem_nhds (closedBall_subset_ball hR hz)] with u hu
      exact hder u hu
    simp [planarLap,hh.fderiv_eq]
  · rw [Extension.field,hder _ (mem_ball_self (hr.trans hR))]
    simp [f]

theorem laplace_pairing (dom : Domain Ω Γ) {A : Scalar Ω →L[ℝ] Plane}
    {ψ : Scalar Ω} {L : Plane →L[ℝ] ℝ}
    (hψ : ∀ z, ⟪ψ,z⟫_ℝ = L (A z))
    (ha : ∀ {v : Plane → ℝ} {z : Scalar Ω}, ContDiff ℝ ∞ v →
      (∀ y ∈ closedBall x r, planarLap v y = 0) →
      ⇑(val Ω (reconstruction dom.curl_bijective z)) =ᵐ[volume.restrict Ω] turn ∘ gradient v →
      A z = Extension.field v x)
    {v : Plane → ℝ} (hv : ContDiff ℝ ∞ v) (hc : HasCompactSupport v) (hs : tsupport v ⊆ Ω)
    (hl : ∀ y ∈ closedBall x r, planarLap v y = 0) :
    (∫ z in Ω, ψ z * planarLap v z) = L (Extension.field v x) := by
  have hw (t : Plane) (ht : t ∈ frontier Ω) : v t = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => ht.2 (dom.isOpen.interior_eq.symm ▸ hs h)
  have hm : MemLp (planarLap v) 2 (volume.restrict Ω) :=
    (planarLap_smooth hv).continuous.memLp_of_hasCompactSupport
      (hc.of_isClosed_subset (isClosed_tsupport _) (planarLap_support v))
  have hr := laplace_reconstruction dom hv hw hm.coeFn_toLp
  rw [← ha hv hl hr,← hψ,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hm.coeFn_toLp] with z hz
  rw [Real.inner_apply,hz]

end Planar.Interior
