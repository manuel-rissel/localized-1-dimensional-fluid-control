module
public import SingleControl.HeightTopologyDisk
public import SingleControl.InteriorBridgeStress

/-! # Translated Euclidean chart disks as auxiliary smooth domains -/

@[expose] public noncomputable section
namespace SingleControl.TorusStress
open Set Filter Metric LocalizedBoundary LocalizedBoundary.Spatial
open Planar.Interior.Shifts SingleControl.HeightTopology
open scoped ContDiff Topology

theorem auxiliary_domain (z : Plane) {r : ℝ} (hr : 0 < r) :
    Domain (disk z r) (frontier (disk z r)) := by
  let e := Homeomorph.subRight z
  have he : disk z r = e ⁻¹' Circle.domain r := by
    ext x
    rw [mem_preimage,Circle.inside hr]
    change (x-z).1^2+(x-z).2^2 < r^2 ↔ (x-z).1^2+(x-z).2^2-r^2 < 0
    exact sub_neg.symm
  have hb : frontier (disk z r) = e ⁻¹' frontier (Circle.domain r) := by
    rw [he,e.preimage_frontier]
  have hc : Convex ℝ (disk z r) := by
    rw [disk_eq]
    exact (convex_ball _ _).linear_preimage Complex.equivRealProdCLM.symm.toLinearMap
  let := hc.contractibleSpace (disk_nonempty z hr)
  refine ⟨disk_open _ _,?_,disk_nonempty z hr,inferInstance,?_,⟨univ,isOpen_univ,by simp⟩,?_⟩
  · rw [disk_eq]
    let c := Complex.equivRealProdCLM
    apply ((isCompact_closedBall (c.symm z) |r|).image c.continuous).isBounded.subset
    exact fun x hx => ⟨c.symm x,ball_subset_closedBall hx,c.apply_symm_apply x⟩
  · intro x hx
    rw [hb] at hx
    obtain ⟨ρ,hρ,hz,hn,hi⟩ := (Circle.smooth hr).smooth _ hx
    refine ⟨fun y => ρ (y-z),hρ.comp (contDiff_id.sub contDiff_const),hz,?_,?_⟩
    · have hd : HasFDerivAt (ρ ∘ (fun y => y-z))
          ((fderiv ℝ ρ (x-z)).comp (ContinuousLinearMap.id ℝ Plane)) x :=
        (hρ.differentiable (by simp) (x-z)).hasFDerivAt.comp x
        ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const z)
      change Spatial.gradient (ρ ∘ (fun y => y-z)) x ≠ 0
      change Spatial.gradient ρ (x-z) ≠ 0 at hn
      simpa only [Spatial.gradient,hd.fderiv,ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.id_apply] using hn
    · filter_upwards [e.continuous.continuousAt.eventually hi] with y hy
      rw [he]
      exact hy
  · obtain ⟨x,hx⟩ := (Circle.smooth hr).accessible
    exact ⟨e.symm x,by rw [hb,mem_preimage,e.apply_symm_apply]; exact hx⟩

end SingleControl.TorusStress
