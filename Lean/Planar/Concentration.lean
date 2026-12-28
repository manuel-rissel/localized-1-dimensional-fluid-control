module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.QuadraticTrace

/-!
# Concentrating a trace under extra linear constraints

In the constrained range argument for Lemma 6.2 the trace map can
have nonclosed range. Linear constraints are imposed before taking
closure, while the normalized test on a small arc can be chosen in
the closure. Continuity of the quadratic integral transfers the estimate.
-/

@[expose] public section
noncomputable section
namespace Planar.Interior
open Set Module

variable {V H D Z Y : Type*} [AddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [AddCommGroup D] [Module ℝ D] [FiniteDimensional ℝ D]
    [AddCommGroup Z] [Module ℝ Z] [FiniteDimensional ℝ Z]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Splitting off the attained constraint values costs finitely many
dimensions even when the constraints are only algebraic. -/
private theorem supplement (τ : V →ₗ[ℝ] H) (C : V →ₗ[ℝ] Z) :
    ∃ F : Submodule ℝ H, FiniteDimensional ℝ F ∧
      LinearMap.range τ ≤ (LinearMap.ker C).map τ ⊔ F := by
  have hc : Function.Surjective C.rangeRestrict := by
    rintro ⟨_,v,rfl⟩
    exact ⟨v,rfl⟩
  obtain ⟨g,hg⟩ := C.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hc)
  refine ⟨(τ.comp g).range, inferInstance, ?_⟩
  rintro _ ⟨v,rfl⟩
  have he : C (g (C.rangeRestrict v)) = C v :=
    congrArg Subtype.val (LinearMap.ext_iff.mp hg (C.rangeRestrict v))
  refine Submodule.mem_sup.mpr ⟨τ (v - g (C.rangeRestrict v)),
    ⟨_,LinearMap.mem_ker.mpr (by rw [map_sub,he,sub_self]),rfl⟩,
    τ (g (C.rangeRestrict v)),⟨C.rangeRestrict v,rfl⟩,?_⟩
  rw [map_sub,sub_add_cancel]

/-- If the trace closure contains the kernel of a finite list of
moments, its restriction by any additional finite list of constraints
still has closure of finite codimension. -/
theorem trace_finite_codimension (τ : V →ₗ[ℝ] H) (O : H →ₗ[ℝ] D)
    (hd : LinearMap.ker O ≤ (LinearMap.range τ).topologicalClosure)
    (C : V →ₗ[ℝ] Z) :
    FiniteDimensional ℝ (H ⧸ ((LinearMap.ker C).map τ).topologicalClosure) := by
  let N := ((LinearMap.ker C).map τ).topologicalClosure
  obtain ⟨F,hF,hτ⟩ := supplement τ C
  obtain ⟨G,hG,hO⟩ := supplement (LinearMap.id : H →ₗ[ℝ] H) O
  have hsub : (LinearMap.range τ).topologicalClosure ≤ N ⊔ F :=
    (LinearMap.range τ).topologicalClosure_minimal
      (hτ.trans (sup_le_sup_right (Submodule.le_topologicalClosure _) _))
      (N.isClosed_sup_finiteDimensional F (Submodule.isClosed_topologicalClosure _))
  have hall : N ⊔ (F ⊔ G) = ⊤ := by
    rw [← sup_assoc]
    rw [LinearMap.range_id,Submodule.map_id] at hO
    exact top_unique (hO.trans (sup_le_sup_right (hd.trans hsub) _))
  have hs : Function.Surjective (N.mkQ.comp (F ⊔ G).subtype) := by
    apply LinearMap.range_eq_top.mp
    rw [LinearMap.range_comp,Submodule.range_subtype]
    exact (Submodule.map_mkQ_eq_top _ _).mpr hall
  exact Module.Finite.of_surjective _ hs

/-- Local test spaces of arbitrarily large dimension. For boundary
integrals these are spans of disjoint bumps on a short arc where the
vector of wall coefficients stays within ε of b. -/
def LocalTraceTests (q : H → Y) (S : Set Y) : Prop :=
  ∀ b ∈ S, ∀ ε : ℝ, 0 < ε → ∀ n : ℕ, ∃ J : (Fin n → ℝ) →ₗ[ℝ] H,
    Function.Injective J ∧ ∀ h ∈ J.range, ‖h‖ = 1 → ‖b - q h‖ < ε

omit [NormedSpace ℝ Y] in
/-- A local space of dimension one greater than the codimension
contains a normalized test satisfying all constraints in the closure. -/
theorem LocalTraceTests.unit {q : H → Y} {S : Set Y} (ht : LocalTraceTests q S)
    {b : Y} (hb : b ∈ S) {ε : ℝ} (hε : 0 < ε)
    (N : Submodule ℝ H) [FiniteDimensional ℝ (H ⧸ N)] :
    ∃ h ∈ N, ‖h‖ = 1 ∧ ‖b - q h‖ < ε := by
  let k := finrank ℝ (H ⧸ N)
  obtain ⟨J,hJ,hq⟩ := ht b hb ε hε (k+1)
  let P := N.mkQ.comp J
  have hP : ¬ Function.Injective P := by
    intro hi
    have hle := LinearMap.finrank_le_finrank_of_injective hi
    rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hle
    exact Nat.not_succ_le_self k hle
  obtain ⟨x,y,hxy,hne⟩ := Function.not_injective_iff.mp hP
  have hw : J (x-y) ≠ 0 := by
    rw [map_sub]
    exact sub_ne_zero.mpr (hJ.ne hne)
  have hm : J (x-y) ∈ N := by
    rw [← Submodule.ker_mkQ N,LinearMap.mem_ker,map_sub,map_sub]
    exact sub_eq_zero.mpr hxy
  have hn : ‖‖J (x-y)‖⁻¹ • J (x-y)‖ = 1 := by
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]
  exact ⟨_,N.smul_mem _ hm,hn,hq _ (J.range.smul_mem _ ⟨x-y,rfl⟩) hn⟩

omit [NormedSpace ℝ Y] in
/-- The approximating field already lies in the joint kernel when it is
chosen to approximate the local test. No continuity of the extra
constraints on the trace space is required. -/
theorem constrained_trace (τ : V →ₗ[ℝ] H) (O : H →ₗ[ℝ] D)
    (hd : LinearMap.ker O ≤ (LinearMap.range τ).topologicalClosure)
    {q : H → Y} (hq : Continuous q) {S : Set Y} (ht : LocalTraceTests q S)
    (C : V →ₗ[ℝ] Z) {b : Y} (hb : b ∈ S) {ε : ℝ} (hε : 0 < ε) :
    ∃ v : V, C v = 0 ∧ ‖b - q (τ v)‖ < ε := by
  let N := ((LinearMap.ker C).map τ).topologicalClosure
  have : FiniteDimensional ℝ (H ⧸ N) := trace_finite_codimension τ O hd C
  obtain ⟨h,hm,_,hest⟩ := ht.unit hb hε N
  have hop : IsOpen {z : H | ‖b - q z‖ < ε} :=
    isOpen_lt (continuous_const.sub hq).norm continuous_const
  change h ∈ closure ((LinearMap.ker C).map τ : Set H) at hm
  obtain ⟨_,hu,v,hv,rfl⟩ := mem_closure_iff.mp hm _ hop hest
  exact ⟨v,LinearMap.mem_ker.mp hv,hu⟩

/-- Apply the finite-codimension step to the original linear condition
and all previously selected mixed terms in the constrained range argument. -/
theorem concentrates_of_local_tests [FiniteDimensional ℝ Y]
    (Q : V →ₗ[ℝ] V →ₗ[ℝ] Y) (τ : V →ₗ[ℝ] H) (O : H →ₗ[ℝ] D)
    (hd : LinearMap.ker O ≤ (LinearMap.range τ).topologicalClosure)
    {q : H → Y} (hq : Continuous q) (he : ∀ v, Q v v = q (τ v))
    {S : Set Y} (ht : LocalTraceTests q S) : Concentrates Q S := by
  intro A b hb ε hε s
  let C : V →ₗ[ℝ] Y × (s → Y × Y) :=
    A.prod (LinearMap.pi fun w : s => (Q w.val).prod (Q.flip w.val))
  obtain ⟨v,hv,hest⟩ := constrained_trace τ O hd hq ht C hb hε
  refine ⟨v,congrArg Prod.fst hv,by rw [he]; exact hest,?_⟩
  intro w hw
  have h : (Q w v,Q v w) = (0,0) := congrFun (congrArg Prod.snd hv) ⟨w,hw⟩
  exact Prod.mk.inj h

/-- The constrained range formula for an arbitrary finite-codimensional subspace.
Restricting the trace to this subspace preserves the finite-codimension
hypothesis used to cancel the remaining mixed terms. -/
theorem range_of_local_tests [FiniteDimensional ℝ Y]
    (Q : V →ₗ[ℝ] V →ₗ[ℝ] Y) (τ : V →ₗ[ℝ] H) (O : H →ₗ[ℝ] D)
    (hd : LinearMap.ker O ≤ (LinearMap.range τ).topologicalClosure)
    {q : H → Y} (hq : Continuous q) (he : ∀ v, Q v v = q (τ v))
    {S : Set Y} (ht : LocalTraceTests q S) (hne : S.Nonempty)
    (hpos : ∀ L : Y →L[ℝ] ℝ, ‖L‖ = 1 → ∃ b ∈ S, 0 < L b)
    (U : Submodule ℝ V) [FiniteDimensional ℝ (V ⧸ U)] (y : Y) :
    ∃ v ∈ U, Q v v = y := by
  let N := (U.map τ).topologicalClosure
  have : FiniteDimensional ℝ (H ⧸ N) := by
    have ht' := trace_finite_codimension τ O hd U.mkQ
    rw [Submodule.ker_mkQ] at ht'
    exact ht'
  have hd' : LinearMap.ker N.mkQ ≤ (τ.comp U.subtype).range.topologicalClosure := by
    simp only [N,Submodule.ker_mkQ,LinearMap.range_comp,Submodule.range_subtype,le_refl]
  have hc := concentrates_of_local_tests (Q.domRestrict₁₂ U U) (τ.comp U.subtype)
    N.mkQ hd' hq (fun u => he u.val) ht
  obtain ⟨u,_,hu⟩ := range_of_concentration _ S hne hpos hc 0 y
  exact ⟨u.val,u.property,hu⟩

end Planar.Interior
