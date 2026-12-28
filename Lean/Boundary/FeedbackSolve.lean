module
public import Boundary.FeedbackBounds
public import Boundary.Volterra

/-!
# Forced strong evolution with an affine term in the curl

Fix an input path. Add its affine correction to the given force and solve
the homogeneous boundary problem. The output curl up to time t depends
only on the input up to time t. The enstrophy bound gives an invariant
set, and the strong stability bound gives a contracting iterate there.
-/
@[expose] public noncomputable section
namespace LocalizedBoundary
open Set Spatial MeasureTheory Filter
open scoped Topology

variable {Ω Γ : Set Plane} {ν T : ℝ} {P : Type*} [TopologicalSpace P] [CompactSpace P]
local notation "τ" => volume.restrict (Icc (0:ℝ) T)

namespace Feedback

omit [CompactSpace P] in
private theorem parametric (d : Feedback Ω P) (hT : 0 < T) (F : ℝ → H Ω)
    (u : C(Icc (0:ℝ) T,Scalar Ω)) (f : P → C(Icc (0:ℝ) T,Scalar Ω))
    {K : ℝ} (hK : 0 ≤ K)
    (hd : ∀ p q (t : Icc (0:ℝ) T), ‖f p t - f q t‖^2 ≤
      K * ∫ s in Ioc (0:ℝ) t.val, ‖d.input hT F p u s - d.input hT F q u s‖^2) :
    Continuous f := by
  let g : P → C(Icc (0:ℝ) T,H Ω) := fun p =>
    ⟨fun t => d.correction hT p u t,
      (d.continuous_correction hT u).comp (continuous_const.prodMk continuous_subtype_val)⟩
  have hg : Continuous g := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact (d.continuous_correction hT u).comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  have hh (p q : P) : dist (f p) (f q) ≤ Real.sqrt (K * (T * dist (g p) (g q)^2)) := by
    apply (ContinuousMap.dist_le (Real.sqrt_nonneg _)).mpr
    intro t
    rw [dist_eq_norm]
    apply Real.le_sqrt_of_sq_le
    apply (hd p q t).trans
    apply mul_le_mul_of_nonneg_left _ hK
    simp only [input,add_sub_add_left_eq_sub]
    have hcp (r : P) : Continuous (d.correction hT r u) :=
      (d.continuous_correction hT u).comp (continuous_const.prodMk continuous_id)
    have hs : Ioc (0:ℝ) t.val ⊆ Icc 0 T := Ioc_subset_Icc_self.trans
      (Icc_subset_Icc_right t.property.2)
    have hi := (((hcp p).sub (hcp q)).norm.pow 2).integrableOn_Ioc (a := 0) (b := t.val)
      (μ := volume)
    calc
      _ ≤ ∫ _ in Ioc (0:ℝ) t.val, dist (g p) (g q)^2 := by
        apply setIntegral_mono_on hi (integrable_const _) measurableSet_Ioc
        intro s h
        have he := ContinuousMap.dist_apply_le_dist (⟨s,hs h⟩ : Icc (0:ℝ) T)
          (f := g p) (g := g q)
        rw [dist_eq_norm (g p _) (g q _)] at he
        exact pow_le_pow_left₀ (norm_nonneg _) he 2
      _ ≤ _ := by
        rw [setIntegral_const,Real.volume_real_Ioc,sub_zero,max_eq_left t.property.1,smul_eq_mul]
        exact mul_le_mul_of_nonneg_right t.property.2 (sq_nonneg _)
  refine continuous_iff_continuousAt.mpr fun p => tendsto_iff_dist_tendsto_zero.mpr ?_
  refine squeeze_zero (fun _ => dist_nonneg) (fun q => hh q p) ?_
  simpa using (((((hg.tendsto p).dist (tendsto_const_nhds (x := g p))).pow 2).const_mul T).const_mul K).sqrt

/-- The external force is merely square integrable. Continuity is imposed
on the affine coefficients alone. -/
theorem solve (d : Feedback Ω P) (h : Domain Ω Γ) (hν : 0 < ν) (hT : 0 < T)
    (x : X Ω) (F : ℝ → H Ω) (hf : MemLp F 2 τ) :
    ∃ u : P → C(Icc (0:ℝ) T,Scalar Ω), Continuous u ∧ ∀ p : P,
      ∃ (a : EnergyVelocity Ω ν T (val Ω x) (d.input hT F p (u p))) (q : CurlPath a),
        ∀ t : Icc (0:ℝ) T, q.z t = u p t := by
  have hm := d.input_mem hT F hf
  let a := fun p u => Classical.choice
    (h.exists_energy_velocity hT hν (val Ω x) (val_mem Ω x) _ (hm p u))
  let q := fun p u => Classical.choice (h.strong_evolution hν T hT x _ (hm p u) (a p u))
  let f : P → C(Icc (0:ℝ) T,Scalar Ω) → C(Icc (0:ℝ) T,Scalar Ω) :=
    fun p u => ⟨fun t => (q p u).z t,continuousOn_iff_continuous_domRestrict.mp (q p u).continuous⟩
  have hd (R : ℝ) (hR : 0 ≤ R) :
      ∃ C' : ℝ, 0 ≤ C' ∧ ∀ p r (u v : C(Icc (0:ℝ) T,Scalar Ω)), ‖v‖ ≤ R →
        ∀ t : Icc (0:ℝ) T, ‖f p u t - f r v t‖^2 ≤ C' *
          ∫ s in Ioc (0:ℝ) t.val, ‖d.input hT F p u s - d.input hT F r v s‖^2 := by
    obtain ⟨M,hM,hb⟩ := d.bound hT F hf R hR
    obtain ⟨C,hC,hc⟩ := h.strong_dependence hν hT x M hM
    exact ⟨C,hC,fun p r u v hv t => hc _ _ (hm p u) (hm r v) (hb r v hv)
      (a p u) (a r v) (q p u) (q r v) t t.property⟩
  have hcont (u) : Continuous fun p => f p u := by
    obtain ⟨C,hC,hc⟩ := hd ‖u‖ (norm_nonneg _)
    exact d.parametric hT F u _ hC (fun p r => hc p r u u le_rfl)
  suffices ∃ u : P → C(Icc (0:ℝ) T,Scalar Ω), Continuous u ∧ ∀ p, f p (u p) = u p by
    obtain ⟨u,hc,he⟩ := this
    exact ⟨u,hc,fun p => ⟨a p (u p),q p (u p),fun t => DFunLike.congr_fun (he p) t⟩⟩
  refine volterra_fixed hT f hcont ?_ ?_
  · obtain ⟨A,B,hA,hB,hb⟩ := d.growth hT F hf
    refine ⟨‖curl Ω x‖^2 + ν⁻¹*A,ν⁻¹*B,by positivity,by positivity,?_⟩
    intro p u t
    have he := (q p u).causal_energy h hν (hm p u) t t.property
    have hn := integral_nonneg (μ := volume.restrict (Ioc (0:ℝ) t.val))
      (fun s => sq_nonneg ‖(q p u).G s‖)
    refine (le_add_of_nonneg_right (mul_nonneg hν.le hn)).trans (he.trans ?_)
    rw [add_assoc, mul_assoc, ← mul_add]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hb p u t) (inv_nonneg.mpr hν.le))
  · intro R hR
    obtain ⟨C,hC,hc⟩ := hd R hR
    obtain ⟨D,hD,he⟩ := d.difference hT F
    refine ⟨C*D,mul_nonneg hC hD,?_⟩
    intro p u v _ hv t
    rw [mul_assoc]
    exact (hc p p u v hv t).trans (mul_le_mul_of_nonneg_left (he p u v t) hC)

end Feedback
end LocalizedBoundary
