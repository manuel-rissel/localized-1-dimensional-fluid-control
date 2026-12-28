module
public import Boundary.GreenPatch
public import Boundary.Piola
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Flux in a wall chart

The transformed field is extended by zero outside the range of the
coordinates. Its support lies in the compact image of the original
support, so that this extension preserves smoothness. The positive
Jacobian identifies its divergence integral with that in the fluid.
-/

@[expose] public noncomputable section
namespace LocalizedBoundary.Green
open Set Spatial MeasureTheory
open scoped ContDiff Topology

variable {Ω : Set Plane} {X : Plane → Plane}

theorem Patch.piola_support (p : Patch Ω) (hk : HasCompactSupport X) :
    tsupport (p.V.indicator (piola p.B X)) ⊆ p.F '' tsupport X := by
  apply closure_minimal _ (hk.isCompact.image p.smoothF.continuous).isClosed
  intro z hz
  have hv : z ∈ p.V := by
    by_contra hn
    exact hz (indicator_of_notMem hn _)
  have hn : X (p.B z) ≠ 0 := by
    intro he
    apply hz
    rw [indicator_of_mem hv]
    simp [piola,he]
  exact ⟨p.B z,subset_tsupport _ hn,p.right hv⟩

theorem Patch.piola_smooth (p : Patch Ω) (hx : ContDiff ℝ ∞ X)
    (hk : HasCompactSupport X) (hs : tsupport X ⊆ p.U) :
    ContDiff ℝ ∞ (p.V.indicator (piola p.B X)) ∧
      HasCompactSupport (p.V.indicator (piola p.B X)) ∧
      tsupport (p.V.indicator (piola p.B X)) ⊆ p.V := by
  have hsub := p.piola_support hk
  have hv := hsub.trans (image_subset_iff.mpr fun _ hz => p.forward (hs hz))
  refine ⟨contDiff_iff_contDiffAt.mpr ?_,
    (hk.isCompact.image p.smoothF.continuous).of_isClosed_subset
      (isClosed_tsupport _) hsub,hv⟩
  intro z
  by_cases hz : z ∈ p.V
  · exact (smooth_piola p.smoothB hx).contDiffAt.congr_of_eventuallyEq
      ((p.openV.eventually_mem hz).mono fun _ h => indicator_of_mem h _)
  · exact contDiff_const.contDiffAt.congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.mp (fun h => hz (hv h)))

private theorem div_inter {U : Set Plane} (ho : IsOpen Ω) (hu : IsOpen U)
    (hs : tsupport X ⊆ U) :
    (∫ x in Ω, div X x) = ∫ x in Ω ∩ U, div X x := by
  rw [← setIntegral_indicator hu.measurableSet]
  apply setIntegral_congr_fun ho.measurableSet
  intro x _
  by_cases hx : x ∈ U
  · exact (indicator_of_mem hx _).symm
  · have hz : x ∉ tsupport X := fun h => hx (hs h)
    rw [indicator_of_notMem hx]
    simp [div,fderiv_of_notMem_tsupport ℝ hz]

theorem Patch.transport (p : Patch Ω) (ho : IsOpen Ω) {X : Plane → Plane}
    (hx : ContDiff ℝ ∞ X) (hk : HasCompactSupport X) (hs : tsupport X ⊆ p.U) :
    (∫ x in Ω, div X x) = ∫ y : ℝ, (p.V.indicator (piola p.B X) (0,y)).1 := by
  let H := {x : Plane | x.1 < 0}
  have hH : IsOpen H := isOpen_lt continuous_fst continuous_const
  have hD := (hH.inter p.openV).measurableSet
  have him : p.B '' (H ∩ p.V) = Ω ∩ p.U := by
    ext z
    constructor
    · rintro ⟨x,⟨hx₀,hv⟩,rfl⟩
      exact ⟨(p.sign _ hv).mpr hx₀,p.back hv⟩
    · rintro ⟨hz,hu⟩
      have hv := p.forward hu
      exact ⟨p.F z,⟨(p.sign _ hv).mp ((p.left hu).symm ▸ hz),hv⟩,p.left hu⟩
  have hd : ∀ z ∈ H ∩ p.V, HasFDerivWithinAt p.B (fderiv ℝ p.B z) (H ∩ p.V) z :=
    fun z _ => (p.smoothB.differentiable (by simp) z).hasFDerivAt.hasFDerivWithinAt
  have hi := p.right.injOn.mono (inter_subset_right (s := H) (t := p.V))
  obtain ⟨hy,hyc,hys⟩ := p.piola_smooth hx hk hs
  rw [← half_div hy hyc,div_inter ho p.openU hs,div_inter hH p.openV hys,← him]
  refine (integral_image_eq_integral_abs_det_fderiv_smul (volume.prod volume) hD hd hi (div X)).trans ?_
  apply setIntegral_congr_fun hD
  intro z hz
  have he : p.V.indicator (piola p.B X) =ᶠ[𝓝 z] piola p.B X :=
    (p.openV.eventually_mem hz.2).mono fun _ hv => indicator_of_mem hv _
  have heq : div (p.V.indicator (piola p.B X)) z = div (piola p.B X) z := by
    unfold div
    rw [he.fderiv_eq]
  dsimp only
  rw [heq,div_piola p.smoothB hx,abs_of_pos (p.pos z hz.2),smul_eq_mul]

end LocalizedBoundary.Green
