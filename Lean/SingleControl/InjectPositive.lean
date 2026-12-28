module
public import SingleControl.InjectAveraging
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Positive window packets and absolute moment bounds -/
@[expose] public noncomputable section
namespace SingleControl.Injection
open Set MeasureTheory Filter SingleControl.Ages LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace
set_option maxHeartbeats 440000

variable {Ω Γ : Set Plane} {S M R K A B : ℝ} {x y : Scalar Ω}
  {F G J : ℝ → H Ω} {z w P : ℝ → Scalar Ω}
local notation "μ" => volume.restrict Ω

open scoped ContDiff
variable {r d ε : ℝ} {n : ℕ} {b : Fin n → ℝ → ℝ} {ψ : Plane → ℝ}
  {D : Set (Reset.Drive Ω d)}


variable {w h : Fin (n+1) → Plane → ℝ} {q : Fin (n+1) → Scalar Ω} {v : Fin (n+1) → ℝ}


variable {a : Fin (n+1) → ℝ → ℝ} {ρ : Plane → ℝ}

theorem Packets.nonnegative (dom : Domain Ω Γ) (hψ : ∀ x ∈ frontier Ω, 0 ≤ ψ x)
    (ha : ∀ j t, 0 ≤ a j t) (hr : 0 < r) (hp : Packets Ω ψ a r q) (j) :
    ∀ᵐ x ∂μ, 0 ≤ q j x := by
  obtain ⟨u,P,Y,hu,hP,h₀,hq⟩ := hp
  have hi : ∀ᵐ x ∂μ, (-P j) 0 x ≤ 0 := by
    rw [Pi.neg_apply,h₀,neg_zero]
    filter_upwards [Lp.coeFn_zero ℝ 2 μ] with y hy
    rw [hy]
    exact le_rfl
  have he := (hP j).neg.upper dom zero_le_one hi
    (Eventually.of_forall (fun t x hx => neg_nonpos.mpr (mul_nonneg
      (div_nonneg (ha j _) hr.le) ((hu hx).symm ▸ hψ x hx))))
    (right_mem_Icc.mpr (sq_nonneg _))
  rw [Pi.neg_apply,hq] at he
  filter_upwards [he,Lp.coeFn_neg (q j)] with x hx hy
  rwa [hy,Pi.neg_apply,neg_nonpos] at hx

theorem higher_integrable (dom : Domain Ω Γ) (hρ : Continuous ρ) (r : ℝ)
    (i : Fin (n+1)) (x : Scalar Ω) :
    Integrable (excess (fun y => ρ y/r) i (⇑x)) μ := by
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr dom.bounded.measure_lt_top.ne
  obtain ⟨B,hB⟩ := dom.bounded.isCompact_closure.exists_bound_of_continuousOn
    (((hρ.div_const r).abs.pow (2*i.val+2)).continuousOn)
  exact ((Lp.memLp x).integrable (by norm_num)).abs.bdd_mul
    ((hρ.div_const r).abs.pow _).aestronglyMeasurable
      (ae_restrict_of_forall_mem dom.isOpen.measurableSet (fun y hy => hB y (subset_closure hy)))

theorem higher_moment {z : Scalar Ω} (hz : ∀ᵐ x ∂μ, 0 ≤ z x) (ρ : Plane → ℝ) (r : ℝ)
    (i : Fin (n+1)) :
    (∫ x, excess (fun y => ρ y/r) i (⇑z) x ∂μ) =
      ∫ x, (ρ x/r)^(2*(i.val+1))*z x ∂μ := by
  refine integral_congr_ae ?_
  filter_upwards [hz] with x hx
  rw [excess,abs_of_nonneg hx,show 2*i.val+2 = 2*(i.val+1) by omega,pow_mul,sq_abs,pow_mul]

/-- Entrywise raw moment convergence including one further row. -/
def Rows (Ω : Set Plane) (ψ ρ : Plane → ℝ) (a : Fin (n+1) → ℝ → ℝ)
    (L : ℕ → Fin (n+1) → ℝ) : Prop :=
  ∀ q : ℝ → Fin (n+1) → Scalar Ω, (∀ᶠ r : ℝ in 𝓝[>] 0, Packets Ω ψ a r (q r)) →
    ∀ k ≤ n+1, ∀ j, Tendsto (fun r =>
      ∫ x in Ω, (ρ x/r)^(2*k)*q r j x) (𝓝[>] 0) (𝓝 (L k j))

theorem rows_limit (dom : Domain Ω Γ) (hψ : ∀ x ∈ frontier Ω, 0 ≤ ψ x)
    (ha : ∀ j t, 0 ≤ a j t) (hρ : Continuous ρ)
    {L : ℕ → Fin (n+1) → ℝ} (hl : Rows Ω ψ ρ a L) :
    MomentLimit Ω ψ ρ a (Matrix.of fun i j => L i.val j) := by
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr dom.bounded.measure_lt_top.ne
  intro q hq
  have ht := hl q hq
  constructor
  · let C := 1+‖fun i : Fin (n+1) => L (i.val+1)‖
    have h : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ i : Fin (n+1), ∀ j,
        (∫ x in Ω, (ρ x/r)^(2*(i.val+1))*q r j x) < C := by
      refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
      have hi := (norm_le_pi_norm (L (i.val+1)) j).trans
        (norm_le_pi_norm (fun k : Fin (n+1) => L (k.val+1)) i)
      have he : L (i.val+1) j < C :=
        ((le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans hi)).trans_lt
          (lt_add_of_pos_left _ zero_lt_one)
      exact (ht _ i.isLt j).eventually (gt_mem_nhds he)
    refine ⟨C,by unfold C; positivity,?_⟩
    filter_upwards [h,hq,self_mem_nhdsWithin] with r h hq hr
    refine ⟨fun j => (Lp.memLp (q r j)).integrable (by norm_num),
      fun i j => higher_integrable dom hρ r i (q r j),?_⟩
    intro i j
    unfold columns
    rw [higher_moment (hq.nonnegative dom hψ ha hr j)]
    exact (h i j).le
  · exact tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j =>
      ht i.val i.isLt.le j

end SingleControl.Injection
