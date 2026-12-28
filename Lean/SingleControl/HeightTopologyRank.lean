module
public import SingleControl.HeightTopologyStrip
public import Mathlib.RingTheory.Finiteness.Finsupp

/-! # Equal weights under arbitrary finitely many linear constraints -/

@[expose] public noncomputable section
namespace SingleControl.HeightTopology
open Set Filter TopologicalSpace Planar.ArcControl LocalizedBoundary.Spatial
open SingleControl.Inlet
open scoped ContDiff Topology Distributions

variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p r : Densities c}

variable {a b : ℝ}

open MeasureTheory
variable {n : ℕ}

def sample (x : Fin n → ℝ) (a b : ℝ) : tests a b →ₗ[ℝ] (Fin n → ℝ) where
  toFun q i := q.val (x i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem interpolate {x : Fin n → ℝ} (hi : Function.Injective x) (hm : ∀ i, x i ∈ Ioo a b) :
    Function.Surjective (sample x a b) := by
  have point (i : Fin n) : ∃ q : tests a b, q.val (x i) = 1 ∧ ∀ j, j ≠ i → q.val (x j) = 0 := by
    let A := range x \ {x i}
    have ha : A.Finite := (finite_range x).sdiff
    obtain ⟨u,hu⟩ := Separate.Level.bump
      (inter_mem (isOpen_Ioo.mem_nhds (hm i)) (ha.isClosed.isOpen_compl.mem_nhds
        (show x i ∈ Aᶜ from fun h => h.2 rfl)))
    have hs : tsupport u ⊆ Ioo a b := hu.trans inter_subset_left
    let q : Window a b := ⟨u,u.contDiff,fun _ h => image_eq_zero_of_notMem_tsupport
      fun h' => h (Ioo_subset_Icc_self (hs h'))⟩
    refine ⟨⟨q,hs⟩,u.eventuallyEq_one.eq_of_nhds,fun j hj => ?_⟩
    exact image_eq_zero_of_notMem_tsupport (f := ⇑u) fun h =>
      (hu h).2 ⟨⟨j,rfl⟩,fun he => hj (hi he)⟩
  choose q h₁ h₀ using point
  intro v
  refine ⟨∑ i, v i • q i,?_⟩
  rw [map_sum]
  ext j
  rw [Finset.sum_apply,Finset.sum_eq_single j]
  · rw [map_smul]
    change v j * (q j).val (x j) = v j
    rw [h₁,mul_one]
  · intro k _ hk
    rw [map_smul]
    change v k * (q k).val (x j) = 0
    rw [h₀ _ _ hk.symm,mul_zero]
  simp

theorem tests_infinite (hab : a < b) : ¬ Module.Finite ℝ (tests a b) := by
  intro h
  let n := Module.finrank ℝ (tests a b)
  let e := (Ioo_infinite hab).natEmbedding _
  let x : Fin (n+1) → ℝ := fun i => (e i.val).val
  have hx : Function.Injective x := fun _ _ he => Fin.ext (e.injective (Subtype.ext he))
  have hn := LinearMap.finrank_le_finrank_of_surjective
    (interpolate hx (fun i => (e i.val).property))
  rw [Module.finrank_pi,Fintype.card_fin] at hn
  exact (Nat.not_succ_le_self n) hn

def moment_map (p : Densities c) : Signal c →ₗ[ℝ] ℝ where
  toFun φ := moment p φ
  map_add' φ ψ := by
    have hc : Continuous (fun y => (y - c.L/2) * deriv p.u y) :=
      (continuous_id.sub continuous_const).mul (p.smooth_u.continuous_deriv (by simp))
    unfold moment
    rw [← intervalIntegral.integral_add
      (f := fun y => (y - c.L/2) * deriv p.u y * φ y)
      (g := fun y => (y - c.L/2) * deriv p.u y * ψ y) ((hc.mul φ.continuous).intervalIntegrable _ _)
      ((hc.mul ψ.continuous).intervalIntegrable _ _)]
    apply intervalIntegral.integral_congr
    intro x _
    exact mul_add _ _ _
  map_smul' a φ := by
    change moment p (a • φ) = a * moment p φ
    rw [moment,moment,← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x _
    exact mul_left_comm _ _ _

theorem infinite_kernel {V : Type} [AddCommGroup V] [Module ℝ V] [Module.Finite ℝ V]
    (hab : a < b) (L : tests a b →ₗ[ℝ] V) : ¬ Module.Finite ℝ (LinearMap.ker L) := by
  intro hk
  have : Module.Finite ℝ ((tests a b) ⧸ LinearMap.ker L) :=
    Module.Finite.of_surjective L.quotKerEquivRange.symm.toLinearMap L.quotKerEquivRange.symm.surjective
  exact tests_infinite hab (Module.Finite.of_submodule_quotient (LinearMap.ker L))

theorem Strip.constraints (h : Strip p a b) (L : Signal c →ₗ[ℝ] (Fin n → ℝ)) :
    ∃ W : Submodule ℝ (Signal c), ¬ Module.Finite ℝ W ∧
      ∀ φ ∈ W, L φ = 0 ∧ moment p φ = 0 ∧ ¬ HeightTest p φ ∧
        (φ ≠ 0 → Overlap p φ) ∧ ∃ q : tests a b, h.lift q = φ := by
  let A := (L.prod (moment_map p)).comp h.lift
  let H := LinearMap.ker A
  let f := h.lift.comp H.subtype
  refine ⟨f.range,?_,?_⟩
  · intro hfin
    apply infinite_kernel h.nonempty A
    exact Module.Finite.of_injective f.rangeRestrict
      (fun x y he => Subtype.ext (h.injective (congrArg Subtype.val he)))
  rintro _ ⟨q,rfl⟩
  have hq : (L (h.lift q.val),moment p (h.lift q.val)) = (0,0) := q.property
  exact ⟨congrArg Prod.fst hq,congrArg Prod.snd hq,h.fails q.val,h.overlap q.val,q.val,rfl⟩

end SingleControl.HeightTopology
