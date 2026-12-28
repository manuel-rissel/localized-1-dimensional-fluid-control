module
public import Boundary.HarmonicPair
public import Boundary.MomentumJet
public import Boundary.VectorEquiv

/-!
# The Sobolev jet of a harmonic stream

On a bounded domain every smooth ambient velocity and its first derivatives
are square integrable. In the jet of a rotated gradient the two terms of the
curl give the diagonal entries of the Hessian of the stream.
-/
@[expose] public noncomputable section
namespace LocalizedBoundary
open Set Spatial MeasureTheory Filter
open scoped ContDiff InnerProductSpace

variable {Ω Γ : Set Plane}

/-- Restriction of a smooth velocity to the fluid, with no boundary condition. -/
theorem Domain.smooth_jet (dom : Domain Ω Γ) {u : Plane → Vec} (hu : ContDiff ℝ ∞ u) :
    ∃ j : H1 Ω, ⇑(j.val 0) =ᵐ[volume.restrict Ω] u ∧
      ∀ i : Fin 2, ⇑(j.val i.succ) =ᵐ[volume.restrict Ω] fun x => fderiv ℝ u x (axis i) := by
  have hk := dom.bounded.isCompact_closure
  have : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.mpr
    ((measure_mono subset_closure).trans_lt hk.measure_lt_top).ne
  have mem (f : Plane → Vec) (hf : Continuous f) : MemLp f 2 (volume.restrict Ω) := by
    obtain ⟨M,hM⟩ := hk.exists_bound_of_continuousOn hf.continuousOn
    apply MemLp.of_bound hf.aestronglyMeasurable M
    filter_upwards [ae_restrict_mem dom.isOpen.measurableSet] with x hx using hM x (subset_closure hx)
  let D (i : Fin 2) := fun x => fderiv ℝ u x (axis i)
  have hD (i : Fin 2) := mem (D i) ((hu.continuous_fderiv (by simp)).clm_apply continuous_const)
  let v : Jet Ω := WithLp.toLp 2 (Fin.cons ((mem u hu.continuous).toLp u)
    (fun i : Fin 2 => (hD i).toLp (D i)))
  have hv : ⇑(v 0) =ᵐ[volume.restrict Ω] u := (mem u hu.continuous).coeFn_toLp
  have hd (i : Fin 2) : ⇑(v i.succ) =ᵐ[volume.restrict Ω] D i := by
    simpa only [v, WithLp.ofLp_toLp, Fin.cons_succ] using (hD i).coeFn_toLp
  refine ⟨⟨v,?_⟩,hv,hd⟩
  rw [mem_H1_iff]
  intro φ hφ k hs i
  rw [integral_congr_ae ((EventuallyEq.refl _ φ).comp₂ (inner ℝ) (hd i)),
    integral_congr_ae ((EventuallyEq.refl _ (fun x => fderiv ℝ φ x (axis i))).comp₂
      (inner ℝ) hv)]
  simp_rw [real_inner_comm (D i _) _,real_inner_comm (u _) _]
  rw [test_parts hφ k hs i hu, neg_neg]

theorem Switched.Stream.jet (s : Switched.Stream) (dom : Domain Ω Γ) (hs : s.Harmonic Ω) :
    ∃ j : H1 Ω, curlJet Ω j.val = 0 ∧
      ⇑(j.val 0) =ᵐ[volume.restrict Ω] (fun x => vector (Extension.field s.ψ x)) := by
  have h := Extension.field_smooth s.smooth
  obtain ⟨j,hj,hd⟩ := dom.smooth_jet (vectorEquiv.contDiff.comp h)
  refine ⟨j,?_,hj⟩
  apply Lp.ext
  filter_upwards [curlJet_ae Ω j.val, hd 0, hd 1, ae_restrict_mem dom.isOpen.measurableSet,
    Lp.coeFn_zero ℝ 2 (volume.restrict Ω)] with x hx h₁ h₂ hΩ hz
  change j.val 1 x = _ at h₁
  change j.val 2 x = _ at h₂
  rw [hx,h₁,h₂,hz, fderiv_comp _ (vectorEquiv.differentiable _) (h.differentiable (by simp) _),
    vectorEquiv.fderiv]
  have hψ := (s.smooth.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
  have hgrad := hψ.hasFDerivAt
  have hX : fderiv ℝ (Extension.field s.ψ) x = _ := ((hgrad.clm_apply (hasFDerivAt_const (0,1) x)).neg.prodMk
    (hgrad.clm_apply (hasFDerivAt_const (1,0) x))).fderiv
  simp [hX, vectorEquiv, vector, axis]
  exact hs x hΩ

end LocalizedBoundary
