module
public import SingleControl.SweepDrift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-! # A comparison tube of arbitrarily small relative cubic width -/
@[expose] public noncomputable section
namespace SingleControl.Reversal
open Set Metric Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Cone.Transition SingleControl.Bracket
open scoped Topology ContDiff
variable {K K' Ω Γ A : Set Plane} {u v : Plane → ℝ} (Y : Extension.Flow K u)
    (Z : Extension.Flow K' v) {σ R : ℝ}
local notation "μ" => volume.restrict Ω


variable {D : Drift Ω} {F : Plane → ℝ} {z : ℝ → Scalar Ω} {e : ℝ → ℝ} {κ ε r : ℝ}

def Accurate (dom : Domain Ω Γ) (Z : Extension.Flow K' v) (A : Set Plane)
    (σ ε r : ℝ) (z : ℝ → Scalar Ω) : Prop :=
  ∀ t ∈ Icc (0:ℝ) 1, ∀ᵐ y ∂μ, r ≤ infDist y A →
    dist (curlVelocity dom (z t) y) ((σ^2*moment t) • vector (Z.Z y)) ≤ σ^2*ε

theorem signed (g : Plane → ℝ) (Z : Extension.Flow (closure Ω) (-g)) (y : Plane) (hy : y ∈ Ω)
    (σ t : ℝ) : (-(σ^2 * moment t)) • turn (gradient g y) =
      ((σ^2*moment t) • vector (Z.Z y)) := by
  rw [Z.agree y (subset_closure hy),neg_smul,← smul_neg]
  congr 1
  ext i
  fin_cases i <;> simp [vector,Extension.field,fderiv_neg]

def follows (D : Drift Ω) (V : ℝ → Plane → Vec) (a : ℝ → Plane) (L q : ℝ) : Prop :=
  ∃ e, Along D a V e L ∧ accumulated e 1 ≤ arcWeight L * q

theorem sweep_follows (dom : Domain Ω Γ) (hf : Continuous F)
    (hA : A.Nonempty) (hr : 0 < r) (hR : Ω ⊆ closedBall (0:Plane) R) :
    ∃ L ≥ 0, ∀ θ > 0, ∃ ε > 0, ∀ᶠ σ : ℝ in 𝓝[>] 0,
      ∀ {κ D z e}, Passage dom Y F σ κ D z e → Accurate dom Z A σ ε r z →
      ∀ a : ℝ → Plane, (∀ t ∈ Icc (0:ℝ) 1,
        a t ∈ closedBall (0:Plane) R ∧ 2*r ≤ infDist (a t) A) →
      follows D (sweep Y Z σ) a L (θ * σ^3) := by
  obtain ⟨C,hC,hc⟩ := sweep_coarse Y Z dom hf
  obtain ⟨B,hB,hb⟩ := sweep_precise Y Z dom
  obtain ⟨T,hT,ht⟩ := sweep_lipschitz Y Z R
  let L := T + C/r
  refine ⟨L,by unfold L; positivity,?_⟩
  intro θ hθ
  let ε := arcWeight L*θ/2
  have hε : 0 < ε := half_pos (mul_pos (arcWeight_pos L) hθ)
  refine ⟨ε,hε,?_⟩
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one,Ioo_mem_nhdsGT
    (div_pos hε (show 0 < 1+B by positivity))] with σ hσ hs
  intro κ D z e h ha a ha'
  have hσ' := Ioo_subset_Icc_self hσ
  have hp := hσ.1
  have hα : 0 ≤ σ^3*ε+B*σ^4 := by positivity
  refine ⟨_,near_arc dom.isOpen h.drift hα hC hr hA
    (fun t ht' y hy => ht σ hσ' t ht' y (hR hy) _ (ha' t ht').1) ?_
    (fun t ht' => (ha' t ht').2),?_⟩
  · intro t ht'
    filter_upwards [hc σ hσ' h t ht',ha t ht',ae_restrict_mem dom.isOpen.measurableSet]
      with y hy hz hyΩ
    exact ⟨hy,fun hy' => hb σ hσ' t ht' y hyΩ z ε (hz hy')⟩
  · have hi : (1:ℝ) ∈ Icc (0:ℝ) 1 := right_mem_Icc.mpr zero_le_one
    apply (accumulated_add h.drift.1 hα hi).trans
    have hu := mul_le_mul_of_nonneg_right ((lt_div_iff₀ (by positivity : 0 < 1+B)).mp hs.2).le
      (pow_nonneg hp.le 3)
    change _ ≤ arcWeight L * (θ * σ^3)
    unfold ε at *
    linarith only [hu,h.error 1 hi]

end SingleControl.Reversal
