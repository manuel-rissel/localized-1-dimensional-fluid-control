module

public import Boundary.Change
public import Boundary.Statement

/-!
# A curl-free jet defines a closed one-form

Pair the two derivatives in the jet with scalar multiples of the coordinate
vectors. After the linear change of variables this gives the usual
distributional symmetry of the mixed derivatives on the Euclidean domain.
-/

@[expose] public section
noncomputable section

namespace LocalizedBoundary

open Set Filter MeasureTheory Spatial
open scoped InnerProductSpace

variable {Ω Γ : Set Plane}

namespace Spatial

theorem region_simplyConnected (h : SimplyConnectedSpace Ω) :
    IsSimplyConnected (region Ω) :=
  vectorEquiv.toHomeomorph.isSimplyConnected_image.mpr h

/-- Scalar form of the weak derivative of component j along axis i. -/
theorem component_test (ho : IsOpen Ω) (u : X Ω) (i j : Fin 2) (q : Vec → ℝ)
    (hq : ContDiff ℝ (⊤ : ℕ∞) q) (k : HasCompactSupport q) (hs : tsupport q ⊆ region Ω) :
    (∫ x in region Ω, val Ω u (vectorEquiv.symm x) j * fderiv ℝ q x (unit i)) =
      -(∫ x in Ω, q (vectorEquiv x) * u.val i.succ x j) := by
  let p := q ∘ vectorEquiv
  let e : Plane → Vec := fun _ => unit j
  have hp : ContDiff ℝ (⊤ : ℕ∞) p := hq.comp vectorEquiv.contDiff
  have hk : HasCompactSupport p := k.comp_homeomorph vectorEquiv.toHomeomorph
  have hv := (mem_H1_iff Ω u.val).mp u.property.1 (p • e) (hp.smul contDiff_const)
    hk.smul_right ((tsupport_smul_subset_left p e).trans (support_test hs)) i
  have hd (x : Plane) : fderiv ℝ (p • e) x (axis i) =
      fderiv ℝ q (vectorEquiv x) (unit i) • unit j := by
    have ha : fderiv ℝ (p • e) x (axis i) = fderiv ℝ p x (axis i) • unit j :=
      congrArg (fun L : Plane →L[ℝ] Vec => L (axis i))
        ((hp.differentiable (by simp) x).hasFDerivAt.smul_const (unit j)).fderiv
    rw [ha]
    unfold p
    rw [fderiv_comp _ (hq.differentiable (by simp) _) (vectorEquiv.differentiable _),
      vectorEquiv.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, e_axis]
  rw [← coord_integral ho]
  rw [← add_eq_zero_iff_eq_neg, add_comm, add_eq_zero_iff_eq_neg] at hv
  simpa [hd,e,p,unit,real_inner_smul_left,EuclideanSpace.inner_single_left,mul_comm]
    using hv

/-- A field of zero curl satisfies the test identity for a weak potential. -/
theorem curl_test (ho : IsOpen Ω) (u : X Ω) (hu : curl Ω u = 0) :
    ∀ i j : Fin 2, ∀ q : Vec → ℝ, ContDiff ℝ (⊤ : ℕ∞) q → HasCompactSupport q →
      tsupport q ⊆ region Ω →
      (∫ x in region Ω, val Ω u (vectorEquiv.symm x) j * fderiv ℝ q x (unit i)) =
        (∫ x in region Ω, val Ω u (vectorEquiv.symm x) i * fderiv ℝ q x (unit j)) := by
  intro i j q hq k hs
  rw [component_test ho u i j q hq k hs, component_test ho u j i q hq k hs]
  congr 1
  apply integral_congr_ae
  filter_upwards [(curl_agrees u 0).mpr hu, Lp.coeFn_zero ℝ 2 (volume.restrict Ω)]
    with x hx hz
  have he : u.val 1 x 1 = u.val 2 x 0 := sub_eq_zero.mp (hx.symm.trans hz)
  apply congrArg (q (vectorEquiv x) * ·)
  fin_cases i <;> fin_cases j
  · rfl
  · exact he
  · exact he.symm
  · rfl

theorem velocity_memLp (ho : IsOpen Ω) (u : H Ω) :
    MemLp (fun x => u (vectorEquiv.symm x)) 2 (volume.restrict (region Ω)) :=
  (Lp.memLp u).comp_measurePreserving (inverse_volume ho)

theorem local_component_memLp (ho : IsOpen Ω) (u : H Ω) (i : Fin 2) (K : Set Vec)
    (_hk : IsCompact K) (hs : K ⊆ region Ω) :
    MemLp (fun x => u (vectorEquiv.symm x) i) 2 (volume.restrict K) :=
  ((velocity_memLp ho u).continuousLinearMap_comp
    (PiLp.proj 2 (fun _ : Fin 2 => ℝ) i : Vec →L[ℝ] ℝ)).mono_measure
      (Measure.restrict_mono_set volume hs)

/-- An approximation by ambient Euclidean gradients is also an approximation
by ambient gradients in the original coordinates. -/
theorem gradientLimit_of_euclid (ho : IsOpen Ω) (u : H Ω)
    (h : ∀ ε : ℝ, 0 < ε → ∃ q : Vec → ℝ, ContDiff ℝ (⊤ : ℕ∞) q ∧
      HasCompactSupport q ∧ eLpNorm
        (fun x => euclidGrad q x - u (vectorEquiv.symm x))
          2 (volume.restrict (region Ω)) < ENNReal.ofReal ε) :
    GradientLimit Ω u := by
  let S : Set (H Ω) := {v | ∃ (q : Plane → ℝ) (hq : ContDiff ℝ (⊤ : ℕ∞) q)
    (k : HasCompactSupport q), gradTest Ω q hq k = v}
  have hc : u ∈ closure S := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨q,hq,k,he⟩ := h ε hε
    have hp := hq.comp vectorEquiv.contDiff
    have hk : HasCompactSupport (q ∘ vectorEquiv) := k.comp_homeomorph vectorEquiv.toHomeomorph
    let v := gradTest Ω (q ∘ vectorEquiv) hp hk
    refine ⟨v,⟨_,hp,hk,rfl⟩,?_⟩
    rw [dist_comm, ← edist_lt_ofReal, Lp.edist_def]
    have hm : AEStronglyMeasurable (⇑v - ⇑u) (volume.restrict Ω) :=
      (Lp.aestronglyMeasurable v).sub (Lp.aestronglyMeasurable u)
    rw [← eLpNorm_comp_measurePreserving hm (inverse_volume ho)]
    refine lt_of_eq_of_lt (eLpNorm_congr_ae ?_) he
    filter_upwards [(inverse_volume ho).quasiMeasurePreserving.ae_eq_comp
      (gradTest_ae Ω (q ∘ vectorEquiv) hp hk)] with x hx
    change v (vectorEquiv.symm x) = gradient (q ∘ vectorEquiv) (vectorEquiv.symm x) at hx
    rw [Function.comp_apply, Pi.sub_apply, hx, pull_grad hq, vectorEquiv.apply_symm_apply]
  obtain ⟨v,hv,ht⟩ := mem_closure_iff_seq_limit.mp hc
  choose q hq k he using hv
  exact ⟨q,hq,k, (funext he).symm ▸ ht⟩

end Spatial

theorem Domain.region_simplyConnected (h : Domain Ω Γ) : IsSimplyConnected (region Ω) :=
  Spatial.region_simplyConnected h.simplyConnected

end LocalizedBoundary
