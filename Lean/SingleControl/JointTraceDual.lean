module
public import SingleControl.JointTraceGreen

/-! # Identifying every joint annihilator -/
@[expose] public noncomputable section
namespace SingleControl.InteriorBridge.Joint
open Metric Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar.Interior Planar.Interior.Tests
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ D : Set Plane} {ι : Type} {x : ι → Plane} {r : ℝ}

variable {dom : Domain Ω Γ} {G : WallGeometry Ω} {K : Scalar Ω →L[ℝ] WallL2}
  (L : ((ι → Plane) × WallL2) →L[ℝ] ℝ) (hk : WallTraceExtension G K)

include hk in
theorem point_zero [Fintype ι] (hD : IsOpen D) (hs : D ⊆ Ω) (hne : D.Nonempty)
    (hx : ∀ i, x i ∈ Ω) (hin : Function.Injective x)
    (hL : ∀ u : tests dom D, L ((fun i => field u (x i)),K (curl Ω u.val)) = 0)
    (y : ι → Plane) : L (y,0) = 0 := by
  classical
  obtain ⟨r,h⟩ := excise dom.isOpen hD hne hx hin
  obtain ⟨P⟩ := probes dom h
  have he : ((y,0) : (ι → Plane) × WallL2) =
      ∑ i, ((Pi.single i (y i),0) : (ι → Plane) × WallL2) := by
    let I := LinearMap.inl ℝ (ι → Plane) WallL2
    change I y = ∑ i, I (Pi.single i (y i))
    rw [← map_sum]
    exact congrArg I (by funext j; rw [Finset.sum_apply,Fintype.sum_pi_single])
  rw [he,map_sum]
  apply Finset.sum_eq_zero
  intro i _
  obtain ⟨v,hv,hc,ht,hh,hval⟩ := h.one_value i (y i)
  rw [← hval]
  exact vanish P L hk hD hs h hL hv hc ht hh

include hk in
theorem trace_dual (dom : Domain Ω Γ) (hD : IsOpen D) (hs : D ⊆ Ω) (hne : D.Nonempty)
    (hL : ∀ u : tests dom D, L (0,K (curl Ω u.val)) = 0) :
    ∃ p : Four, p.radial = 0 ∧ ∀ z, L (0,K z) = ⟪p.scalar dom,z⟫_ℝ := by
  let A := L.comp ((0 : Scalar Ω →L[ℝ] (ι → Plane)).prod K)
  let w := (InnerProductSpace.toDual ℝ (Scalar Ω)).symm A
  have he (z : Scalar Ω) : ⟪w,z⟫_ℝ = L (0,K z) := by
    unfold w
    rw [InnerProductSpace.toDual_symm_apply]
    rfl
  let _ := dom.simplyConnected
  have hc : IsPreconnected Ω := isPreconnected_iff_preconnectedSpace.mpr inferInstance
  obtain ⟨p,hp,hw⟩ := punctured_polynomial dom dom.isOpen hc (Subset.refl Ω)
    hD hs hne (ψ := w) (fun u => (he _).trans (hL u)) (by
      intro v hv hk' hs'
      have hm : MemLp (planarLap v) 2 (volume.restrict Ω) :=
        (planarLap_smooth hv).continuous.memLp_of_hasCompactSupport
          (hk'.of_isClosed_subset (isClosed_tsupport _) (planarLap_support v))
      have hh := he (hm.toLp _)
      rw [hk.compact_zero dom.isOpen hv hs' hm.coeFn_toLp,
        show ((0,0) : (ι → Plane) × WallL2) = 0 from rfl,map_zero,L2.inner_def] at hh
      refine (integral_congr_ae ?_).trans hh
      filter_upwards [hm.coeFn_toLp] with a ha
      rw [Real.inner_apply,ha])
  have hh : w = p.scalar dom := Lp.ext (hw.trans (p.coe_scalar dom).symm)
  exact ⟨p,hp,fun z => (he z).symm.trans (by rw [hh])⟩

end SingleControl.InteriorBridge.Joint

