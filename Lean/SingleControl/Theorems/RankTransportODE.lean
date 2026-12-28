module

public import FlowAnalysis.StrongLinearEvolution
public import Mathlib.Analysis.Normed.Group.Quotient
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # The finite family of transported quotient classes

A family of classes, initially zero, stays zero if their derivatives are
fixed linear combinations of the same classes. This is a global argument
for both signs of time. The target can be infinite dimensional.
-/

@[expose] public noncomputable section
namespace SingleControl.Theorems.RankTransport
open Set Filter
open scoped Topology

variable {X Y A : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [AddCommGroup A] [Module ℝ A] [FiniteDimensional ℝ A]

theorem finite_motion (U : ℝ → A →ₗ[ℝ] Y) (hz : ∀ a, U 0 a = 0)
    (hd : ∀ a, ∃ b, ∀ t, HasDerivAt (fun r => U r a) (U t b) t)
    (t : ℝ) (a : A) : U t a = 0 := by
  let ι := Fin (Module.finrank ℝ A)
  let e := Module.finBasis ℝ A
  choose b hb using hd
  let F : ℝ → ι → Y := fun r i => U r (e i)
  let L : (ι → Y) →L[ℝ] (ι → Y) := ContinuousLinearMap.pi fun i =>
    ∑ j : ι, (e.repr (b (e i)) j) • ContinuousLinearMap.proj j
  have he (r : ℝ) (i : ι) : L (F r) i = U r (b (e i)) := by
    change (∑ j : ι, (e.repr (b (e i)) j) •
      (ContinuousLinearMap.proj j : (ι → Y) →L[ℝ] Y)) (F r) = _
    rw [sum_apply]
    simp only [smul_apply,ContinuousLinearMap.proj_apply,F]
    simpa only [map_sum,map_smul] using congrArg (U r) (e.sum_repr (b (e i)))
  have hF (r : ℝ) : HasDerivAt F (L (F r)) r := by
    refine hasDerivAt_pi.mpr fun i => ?_
    rw [he]
    exact hb (e i) r
  have h0 (r : ℝ) : HasDerivAt (fun _ : ℝ => (0 : ι → Y)) (L 0) r := by
    rw [map_zero]
    exact hasDerivAt_const _ _
  have h := FlowAnalysis.StrongLinearEvolution.solution_unique_from
    (fun _ => L) ‖L‖ (norm_nonneg _) (fun _ => le_rfl)
    F (fun _ => 0) hF h0 0 (funext fun _ => hz _)
  have hg (i : ι) : U t (e i) = 0 := congrFun (congrFun h t) i
  rw [← e.sum_repr a,map_sum]
  simp only [map_smul,hg,smul_zero,Finset.sum_const_zero]

/-- Inverse image of the finite-dimensional family in the quotient. -/
def enlarged (M : Submodule ℝ X) (F : A →ₗ[ℝ] X) : Submodule ℝ X :=
  ((M.mkQ.comp F).range).comap M.mkQ

theorem enlarged_closed {M : Submodule ℝ X} (hc : IsClosed (M : Set X)) (F : A →ₗ[ℝ] X) :
    IsClosed (enlarged M F : Set X) :=
  (M.mkQ.comp F).range.closed_of_finiteDimensional.preimage M.continuous_mkQ

omit [FiniteDimensional ℝ A] in
theorem mem_enlarged {M : Submodule ℝ X} {F : A →ₗ[ℝ] X} {x : X} :
    x ∈ enlarged M F ↔ ∃ a, x - F a ∈ M := by
  change (∃ a, M.mkQ (F a) = M.mkQ x) ↔ _
  exact exists_congr fun a => eq_comm.trans (Submodule.Quotient.eq M)

omit [FiniteDimensional ℝ A] in
theorem range_mem (M : Submodule ℝ X) (F : A →ₗ[ℝ] X) (a : A) :
    F a ∈ enlarged M F := by
  exact ⟨a,rfl⟩

omit [FiniteDimensional ℝ A] in
theorem sub_enlarged (M : Submodule ℝ X) (F : A →ₗ[ℝ] X) : M ≤ enlarged M F := by
  intro x hx
  exact mem_enlarged.mpr ⟨0,by rw [map_zero,sub_zero]; exact hx⟩

/-- Product rule for a strongly continuous evolution on a moving test.
It does not require differentiability in the operator norm. -/
theorem moving_derivative (U : ℝ → X →L[ℝ] Y)
    (hc : Continuous (fun q : ℝ × X => U q.1 q.2))
    {f : ℝ → X} {t : ℝ} {v : X} {w : Y}
    (hu : HasDerivAt (fun r => U r (f t)) w t) (hf : HasDerivAt f v t) :
    HasDerivAt (fun r => U r (f r)) (w + U t v) t := by
  rw [hasDerivAt_iff_tendsto_slope_zero] at hu hf ⊢
  have ht : Tendsto (fun h : ℝ => t+h) (𝓝[≠] 0) (𝓝 t) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := t)).add
      (show Tendsto (fun h : ℝ => h) (𝓝[≠] 0) (𝓝 (0:ℝ)) from nhdsWithin_le_nhds)
  have hv := (hc.tendsto (t,v)).comp (ht.prodMk_nhds hf)
  apply (hu.add hv).congr'
  filter_upwards with h
  change h⁻¹ • (U (t+h) (f t) - U t (f t)) + U (t+h) (h⁻¹ • (f (t+h)-f t)) =
    h⁻¹ • (U (t+h) (f (t+h)) - U t (f t))
  rw [map_smul,map_sub,← smul_add]
  congr 1
  abel

/-- A derivative in a fixed closed subspace gives a constant class. -/
theorem constant_class {M : Submodule ℝ X} (hc : IsClosed (M : Set X))
    {f : ℝ → X} (hd : ∀ t, ∃ w ∈ M, HasDerivAt f w t) (t : ℝ) :
    M.mkQ (f t) = M.mkQ (f 0) := by
  have h (r : ℝ) : HasDerivAt (fun s => M.mkQL (f s)) 0 r := by
    obtain ⟨w,hw,h⟩ := hd r
    have he : M.mkQL w = 0 := (Submodule.Quotient.mk_eq_zero M).mpr hw
    rw [← he]
    exact M.mkQL.hasFDerivAt.comp_hasDerivAt _ h
  exact is_const_of_deriv_eq_zero (fun r => (h r).differentiableAt) (fun r => (h r).deriv) t 0

end SingleControl.Theorems.RankTransport
