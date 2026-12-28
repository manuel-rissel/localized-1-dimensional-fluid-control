module
public import SingleControl.EndpointRankSteering
public import Mathlib.Analysis.Distribution.ContDiffMapSupportedIn
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-! # The two spaces of control coefficients

The ambient space has the uniform topology of all derivatives of the
zero extension, with the whole closed time interval as fixed compact
set. Requiring support in the open interval gives the subspace topology.
The image under the first jet carries the weaker C¹ norm.
-/

@[expose] public noncomputable section
namespace SingleControl.EndpointRank
open Set Filter Metric MeasureTheory TopologicalSpace
open scoped Topology ContDiff Distributions

/-- Fixed compact interval for the smooth topology. -/
def window (a T : ℝ) : Compacts ℝ := ⟨Icc a T,isCompact_Icc⟩

/-- Set the last argument to true to impose the integral constraint. -/
def space (a T : ℝ) (wall : Bool) : Submodule ℝ 𝓓_{window a T}(ℝ,ℝ) where
  carrier := {f | tsupport (⇑f) ⊆ Ioo a T ∧ (wall = true → (∫ t in a..T, f t) = 0)}
  zero_mem' := by
    change tsupport (0 : ℝ → ℝ) ⊆ Ioo a T ∧ (wall = true → (∫ _t in a..T, (0:ℝ)) = 0)
    simp
  add_mem' := by
    rintro f g ⟨hf,hf'⟩ ⟨hg,hg'⟩
    refine ⟨(tsupport_add f g).trans (union_subset hf hg),fun hw => ?_⟩
    change (∫ t in a..T, f t + g t) = 0
    rw [intervalIntegral.integral_add (f.contDiff.continuous.intervalIntegrable _ _)
      (g.contDiff.continuous.intervalIntegrable _ _), hf' hw,hg' hw,add_zero]
  smul_mem' := by
    rintro c f ⟨hf,hf'⟩
    refine ⟨(tsupport_smul_subset_right (fun _ => c) f).trans hf,fun hw => ?_⟩
    change (∫ t in a..T, c • f t) = 0
    rw [intervalIntegral.integral_smul,hf' hw,smul_zero]

variable {a T : ℝ} {wall : Bool}

/-- Every smooth coefficient with the stated support and integral belongs
to the space. Compact support follows from the bounded interval. -/
def bundle (f : ℝ → ℝ) (hs : ContDiff ℝ ∞ f) (ht : tsupport f ⊆ Ioo a T)
    (hz : wall = true → (∫ t in a..T, f t) = 0) : space a T wall :=
  ⟨⟨f,hs,fun _ h => image_eq_zero_of_notMem_tsupport
    (fun hx => h (Ioo_subset_Icc_self (ht hx)))⟩,ht,hz⟩

/-- The full-interval and final-window integral constraints agree. -/
theorem window_integral {f : ℝ → ℝ} (ha : 0 ≤ a) (hc : Continuous f)
    (ht : tsupport f ⊆ Ioo a T) :
    (∫ t in a..T, f t) = ∫ t in (0:ℝ)..T, f t := by
  have hz : EqOn f 0 (uIcc 0 a) := by
    rw [uIcc_of_le ha]
    exact fun _ h => image_eq_zero_of_notMem_tsupport (fun hx => h.2.not_gt (ht hx).1)
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 a) (hc.intervalIntegrable a T), intervalIntegral.integral_congr hz]
  simp

def restrictWindow (a T : ℝ) :
    𝓓_{window a T}(ℝ,ℝ) →L[ℝ] C(Icc a T, ℝ) where
  toFun f := ⟨fun t => f t, f.contDiff.continuous.comp continuous_subtype_val⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := by
    let F : C(𝓓_{window a T}(ℝ,ℝ) × Icc a T,ℝ) :=
      ⟨fun p => p.1 p.2, continuous_fst.eval (continuous_subtype_val.comp continuous_snd)⟩
    exact F.curry.continuous

def derivative (a T : ℝ) :
    𝓓_{window a T}(ℝ,ℝ) →L[ℝ] 𝓓_{window a T}(ℝ,ℝ) :=
  (ContDiffMapSupportedIn.postcompCLM (ContinuousLinearMap.apply ℝ ℝ (1:ℝ))).comp
    (ContDiffMapSupportedIn.fderivCLM ℝ ⊤ ⊤)

/-- Value and first derivative in the uniform norm. -/
def jet (a T : ℝ) (wall : Bool) :
    space a T wall →L[ℝ] C(Icc a T, ℝ) × C(Icc a T, ℝ) :=
  ((restrictWindow a T).prod ((restrictWindow a T).comp (derivative a T))).comp
    (space a T wall).subtypeL

theorem jet_value (f : space a T wall) (t : Icc a T) :
    (jet a T wall f).1 t = f.val t := rfl

theorem jet_deriv (f : space a T wall) (t : Icc a T) :
    (jet a T wall f).2 t = deriv f.val t := by
  change ((ContDiffMapSupportedIn.fderivCLM ℝ ⊤ ⊤ f.val) t) 1 = _
  rw [ContDiffMapSupportedIn.fderivCLM_apply_of_le ℝ _ le_top]
  rfl

/-- The same smooth coefficients with the C¹ norm. -/
abbrev Coeff (a T : ℝ) (wall : Bool) := ↥(jet a T wall).toLinearMap.range

/-- Continuous identification from the smooth topology to the C¹ topology. -/
def weaken (a T : ℝ) (wall : Bool) : space a T wall →L[ℝ] Coeff a T wall :=
  (jet a T wall).rangeRestrict

theorem weaken_surjective (a T : ℝ) (wall : Bool) : Function.Surjective (weaken a T wall) := by
  rintro ⟨z,f,hf⟩
  exact ⟨f,Subtype.ext hf⟩

theorem weaken_injective (a T : ℝ) (wall : Bool) : Function.Injective (weaken a T wall) := by
  intro f g h
  apply Subtype.ext
  apply ContDiffMapSupportedIn.ext
  intro t
  by_cases ht : t ∈ Ioo a T
  · exact congrArg (fun z : Coeff a T wall => z.val.1 ⟨t,Ioo_subset_Icc_self ht⟩) h
  · exact (image_eq_zero_of_notMem_tsupport (fun hx => ht (f.property.1 hx))).trans
      (image_eq_zero_of_notMem_tsupport (fun hx => ht (g.property.1 hx))).symm

/-- Joint continuity of the coefficient and its time derivative suffices. -/
theorem continuous_weaken {K : Type} [TopologicalSpace K] (f : K → space a T wall)
    (h : ∀ n : ℕ, Continuous (fun p : K × ℝ => iteratedDeriv n (f p.1).val p.2)) :
    Continuous (weaken a T wall ∘ f) := by
  have hc (n : ℕ) : Continuous (fun p : K × Icc a T => iteratedDeriv n (f p.1).val p.2) :=
    (h n).comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  let G (n : ℕ) : C(K × Icc a T, ℝ) := ⟨_,hc n⟩
  have he : jet a T wall ∘ f = fun k => ((G 0).curry k, (G 1).curry k) := by
    funext k
    refine Prod.ext (ContinuousMap.ext fun t => ?_) (ContinuousMap.ext fun t => ?_)
    · exact (jet_value (f k) t).trans (congrFun iteratedDeriv_zero t.val).symm
    · exact (jet_deriv (f k) t).trans (congrFun iteratedDeriv_one t.val).symm
  have hjet : Continuous (jet a T wall ∘ f) := by
    rw [he]
    exact (G 0).curry.continuous.prodMk (G 1).curry.continuous
  exact hjet.subtype_mk (fun k => ⟨f k,rfl⟩)

end SingleControl.EndpointRank
