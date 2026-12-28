module
public import SingleControl.PulseCoordinatesFields

/-! # Bounded coordinate choices for a finite family of generators -/

@[expose] public noncomputable section
namespace SingleControl.ImpulseData.Coordinates
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology

variable {Ω Γ : Set Plane} {η : Type} [Fintype η]

/-- Choose one linear right inverse on the span, even when the generators
are dependent. Its operator norm is independent of the mesh. -/
theorem right_inverse (Z : η → H Ω) :
    ∃ D : (Submodule.span ℝ (range Z)) →L[ℝ] (η → ℝ),
      ∀ u, (∑ j, D u j • Z j) = (u : H Ω) := by
  let S := Submodule.span ℝ (range Z)
  let _ : FiniteDimensional ℝ S := FiniteDimensional.span_of_finite ℝ (finite_range Z)
  let L := Fintype.linearCombination ℝ Z
  have he : LinearMap.range L = S := Fintype.range_linearCombination ℝ Z
  let J := L.codRestrict S (fun w => he ▸ LinearMap.mem_range_self L w)
  have hJ : Function.Surjective J := by
    rintro ⟨u,hu⟩
    rw [← he] at hu
    obtain ⟨w,hw⟩ := hu
    exact ⟨w,Subtype.ext hw⟩
  obtain ⟨D,hD⟩ := J.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hJ)
  refine ⟨D.toContinuousLinearMap,fun u => ?_⟩
  have h : J (D u) = u := DFunLike.congr_fun hD u
  exact (Fintype.linearCombination_apply ℝ Z (D u)).symm.trans (congrArg Subtype.val h)

/-- A uniform spatial L² bound gives a common scalar cap for every
generator coefficient on every mesh. -/
theorem bounded_weights {ι : ℕ → Type} (Z : η → H Ω) (U : ∀ n, ι n → H Ω)
    (hu : ∀ n i, U n i ∈ Submodule.span ℝ (range Z)) {R : ℝ}
    (hb : ∀ n i, ‖U n i‖ ≤ R) :
    ∃ (w : ∀ n, η → ι n → ℝ) (C : ℝ), 0 ≤ C ∧ (∀ n j i, |w n j i| ≤ C) ∧
      ∀ n i, (∑ j, w n j i • Z j) = U n i := by
  obtain ⟨D,hD⟩ := right_inverse Z
  let u (n : ℕ) (i : ι n) : Submodule.span ℝ (range Z) := ⟨U n i,hu n i⟩
  refine ⟨fun n j i => D (u n i) j,‖D‖ * |R|,mul_nonneg (norm_nonneg D) (abs_nonneg _),
    fun n j i => ?_,fun n i => hD (u n i)⟩
  rw [← Real.norm_eq_abs]
  exact (norm_le_pi_norm _ j).trans ((D.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left ((hb n i).trans (le_abs_self _)) (norm_nonneg D)))

local notation "μ" => volume.restrict Ω

theorem sum_ae {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {z : η → Lp E 2 μ} {v : η → Plane → E}
    (he : ∀ j, ⇑(z j) =ᵐ[μ] v j) (w : η → ℝ) :
    ⇑(∑ j, w j • z j : Lp E 2 μ) =ᵐ[μ] fun x => ∑ j, w j • v j x := by
  filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun j => w j • z j),
    ae_all_iff.mpr he,ae_all_iff.mpr (fun j => Lp.coeFn_smul (w j) (z j))] with x hx hv hs
  rw [hx,Finset.sum_apply]
  exact Finset.sum_congr rfl fun j _ => by rw [hs j,Pi.smul_apply,hv j]

variable {W : η → Plane → Plane} {U : H Ω}

theorem field_ae (dom : Domain Ω Γ) (hW : ∀ j, ContinuousOn (W j) (closure Ω))
    (w : η → ℝ) (hw : (∑ j, w j • samples dom hW j) = U) :
    (fun x => vectorEquiv.symm (U x)) =ᵐ[μ] fun x => ∑ j, w j • W j x := by
  rw [← hw]
  have he (j) : ⇑(samples dom hW j) =ᵐ[μ] fun x => vectorEquiv (W j x) := spatial_ae dom (hW j)
  filter_upwards [sum_ae he w] with x hx
  simp only [hx,map_sum,map_smul,vectorEquiv.symm_apply_apply]

end SingleControl.ImpulseData.Coordinates
