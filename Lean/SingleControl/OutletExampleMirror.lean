module
public import SingleControl.OutletExampleProfiles

/-! # Symmetry of the original pair of arcs and its loss after rotation -/

@[expose] public noncomputable section
namespace SingleControl.OutletExample
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open Planar.ArcControl SingleControl.Reflection SingleControl.Invisible
open scoped Topology InnerProductSpace ContDiff Real

open Planar.InletProof

theorem inlet_image (t : ℝ) : left.ξ (left.L-t) = diameter.act (left.ξ t) := by
  change point (2*mid-t) = diameter.act (point t)
  rw [diameter_act]
  simp only [point,show 2*mid-t-mid = -(t-mid) by ring,Real.cos_neg,Real.sin_neg]

theorem outlet_image (t : ℝ) : left.ξ (left.d+left.e-t) = diameter.act (left.ξ t) := by
  change point (left.d+left.e-t) = diameter.act (point t)
  rw [diameter_act]
  have he : left.d+left.e-t-mid = 2*π-(t-mid) := by unfold left arcs; dsimp; ring
  simp [point,he,Real.cos_two_pi_sub,Real.sin_two_pi_sub]

theorem left_symmetric : Symmetric diameter original spin := by
  refine Geometric.symmetric ⟨diameter_maps,?_⟩
  rintro t (ht|ht)
  · have ht' : left.L-t ∈ Ioo 0 left.L := ⟨sub_pos.mpr ht.2,sub_lt_self _ ht.1⟩
    refine ⟨_,Or.inl ht',inlet_image t,?_,odd t⟩
    rw [flux_in original ht',flux_in original ht,neg_inj]
    have h := parity 0 left.L t
    rw [zero_add] at h
    exact h
  · have ht' : left.d+left.e-t ∈ Ioo left.d left.e :=
      ⟨by linarith [ht.2],by linarith [ht.1]⟩
    refine ⟨_,Or.inr ht',outlet_image t,?_,?_⟩
    · rw [flux_out original ht',flux_out original ht]
      exact parity left.d left.e t
    · have hz (x : ℝ) (hx : x ∈ Ioo left.d left.e) : spin x = 0 :=
        spin_trace.off x fun h => (h.2.trans left.gap).not_ge hx.1.le
      rw [hz _ ht',hz _ ht,neg_zero]

theorem normal_fixed {S : Mirror} (h : Geometric S shifted spin) {x : ℝ}
    (hx : x ∈ Planar.ArcControl.region moved) (he : Reflection.flip moved x = x) :
    S.L (moved.n x) = moved.n x := by
  have hv := (h.arclength x hx).2.1
  rw [he] at hv
  exact (normal_image h.maps hx hx hv).symm

theorem no_moved_mirror : NoReflection shifted spin := by
  rw [noReflection_iff]
  rintro ⟨S,h⟩
  let b := π+mid+shift
  have hi : mid ∈ Ioo 0 moved.L := ⟨mid_pos,by change mid < 2*mid; linarith [mid_pos]⟩
  have ho : b ∈ Ioo moved.d moved.e :=
    ⟨sub_lt_self _ width_pos,lt_add_of_pos_right _ width_pos⟩
  have h₁ := normal_fixed h.geometric (Or.inl hi) (by
    rw [flip_in hi]; change 2*mid-mid = mid; ring)
  have h₂ := normal_fixed h.geometric (Or.inr ho) (by
    rw [flip_out ho]; change b-halfWidth+(b+halfWidth)-b=b; ring)
  have hz := S.self_adjoint (turn (moved.n mid)) (moved.n b)
  rw [S.anti,h₁,h₂,inner_neg_left] at hz
  have hv : ⟪turn (moved.n mid),moved.n b⟫_ℝ = -Real.sin shift := by
    change ⟪turn (vector (point mid)),vector (point b)⟫_ℝ = _
    rw [PiLp.inner_apply,Fin.sum_univ_two,Real.inner_apply,Real.inner_apply]
    simp [point,vector,show b-mid = shift + π by unfold b;ring,Real.sin_add_pi]
  rw [hv] at hz
  linarith [Real.sin_pos_of_pos_of_lt_pi shift_pos shift_lt]

end SingleControl.OutletExample
