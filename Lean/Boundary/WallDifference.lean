module
public import Boundary.FastFlux
public import Boundary.WallLinear
public import Boundary.CurlDifference

/-!
# Subtraction of the forced zero-trace scalar

For a common drift, subtracting the zero-trace solution cancels the
prescribed body force. Its gradient belongs to the Dirichlet graph,
so the trace of the remaining scalar is unchanged.
-/

@[expose] public noncomputable section
namespace LocalizedBoundary
open Set Spatial MeasureTheory Filter
open scoped InnerProductSpace

variable {Ω : Set Plane} {κ ν b S δ : ℝ} {D : ℝ → Scalar Ω →L[ℝ] H Ω}
  {z u : ℝ → Scalar Ω} {G W F : ℝ → H Ω} {f g : ℝ → Plane → ℝ}

theorem WallPath.sub (p : WallPath κ S D u W f) (q : WallPath κ S D z G g) :
    WallPath κ S D (u-z) (W-G) (fun t x => f t x - g t x) := by
  simpa only [sub_eq_add_neg] using p.add q.neg

/-- Subtract a forced homogeneous Dirichlet solution from a scalar with
the same force and a prescribed boundary value. -/
theorem weak_difference (h : WeakDirichlet ν b S δ F D z G)
    (hf : MemLp (fun t => F (fastTime b S δ t)) 2 (volume.restrict (Icc 0 S)))
    (hu : ContinuousOn u (Icc 0 S))
    (hw : MemLp W 2 (volume.restrict (Icc 0 S)))
    (hg : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) S), LiftGraph (u t) (W t) (f t))
    (he : WeakFlux S u (fun t => D t (u t) - (δ*ν) • W t +
      δ • turnField Ω (F (fastTime b S δ t)))) :
    WallPath (δ*ν) S D (u-z) (W-G) f := by
  refine ⟨hu.sub h.continuous, ?_, hw.sub h.dissipation, h.drift, h.bound, ?_⟩
  · filter_upwards [hg, h.gradient] with t ht hz
    obtain ⟨hs, r, R, hr, h₁, h₂⟩ := ht
    refine ⟨hs, r - z t, R - G t, hr.sub hz, ?_, ?_⟩
    · filter_upwards [h₁, Lp.coeFn_sub (u t) (z t), Lp.coeFn_sub r (z t)]
        with x hx h₃ h₄
      simp only [Pi.sub_apply, h₃, h₄, hx]
      abel
    · filter_upwards [h₂, Lp.coeFn_sub (W t) (G t), Lp.coeFn_sub R (G t)]
        with x hx h₃ h₄
      simp only [Pi.sub_apply, h₃, h₄, hx]
      abel
  let A (t : ℝ) := D t (z t) - (δ*ν) • G t + δ • turnField Ω (F (fastTime b S δ t))
  have hF := ((turnField Ω).comp_memLp' hf).const_smul δ
  have ha : MemLp A 2 (volume.restrict (Icc 0 S)) :=
    (h.transport.sub (h.dissipation.const_smul (δ*ν))).add hF
  have hz : WeakFlux S z A := by
    intro q t ht
    have hi : IntervalIntegrable A volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        (IntegrableOn.mono_set (ha.integrable (by norm_num)) (Icc_subset_Icc_right ht.2))
    refine (h.equation q t ht).trans (Eq.trans ?_
      ((innerSL ℝ (testGrad Ω q)).intervalIntegral_comp_comm hi))
    apply intervalIntegral.integral_congr
    intro s _
    simp only [A, innerSL_apply_apply, inner_add_right, inner_sub_right,
      real_inner_smul_right, pairing_turnField (testGrad Ω q) (F (fastTime b S δ s))]
    ring
  refine (he.sub hz (((drift_memLp h.bound hu).sub (hw.const_smul (δ*ν))).add hF)
    ha).congr_flux ?_
  filter_upwards with t
  simp only [A, Pi.sub_apply, map_sub, smul_sub]
  abel

end LocalizedBoundary
