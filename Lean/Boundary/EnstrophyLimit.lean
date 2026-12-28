module
public import Boundary.EnstrophyTruncation
public import Boundary.GradientLimit
public import Boundary.CurlBoundLimit

/-!
# Passage of enstrophy bounds to a velocity limit

The velocity compactness argument supplies convergence in the time
integral of the squared velocity norm. Each finite projection of the
curl is continuous for that topology. Weak compactness of the gradients
and the continuous Dirichlet primitive give the derivative of the limit.
-/
@[expose] public noncomputable section
namespace LocalizedBoundary
open Set Spatial MeasureTheory Filter
open scoped Topology InnerProductSpace
variable {Ω Γ : Set Plane} {K ν T : ℝ}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)

namespace ModeSystem
variable {h : Domain Ω Γ} {m : DirichletModes Ω} {l : VelocityInterpolation Ω K}
  {s : Finset m.ι} (A : ModeSystem h m l ν s) (x : X Ω) (F : ℝ → H Ω)
  (p : (A.system.projected A.j (val Ω x) F).EnergySolution T)

def curlBudget (ν T : ℝ) (x : X Ω) (F : ℝ → H Ω) :=
  ‖curl Ω x‖^2 + ν⁻¹ * (∫ r in Icc 0 T, ‖F r‖^2)

theorem enstrophy_bound (hν : 0 < ν) (hf : MemLp F 2 τ) (t : ℝ) (ht : t ∈ Icc 0 T) :
    ‖curl Ω (A.jet (p.u t))‖^2 ≤ curlBudget ν T x F := by
  have hn : 0 ≤ ∫ r in (0:ℝ)..t, ‖A.gradCurl (p.u r)‖^2 :=
    intervalIntegral.integral_nonneg ht.1 (fun _ _ => sq_nonneg _)
  exact (le_add_of_nonneg_right (mul_nonneg hν.le hn)).trans
    (A.enstrophy x F p hν hf t ht)

theorem dissipation_bound (hν : 0 < ν) (hf : MemLp F 2 τ) (hT : 0 ≤ T) :
    (∫ t in Icc 0 T, ‖A.gradCurl (p.u t)‖^2) ≤ curlBudget ν T x F / ν := by
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hT,le_div_iff₀ hν,mul_comm]
  exact (le_add_of_nonneg_left (sq_nonneg _)).trans (A.enstrophy x F p hν hf T ⟨hT,le_rfl⟩)

end ModeSystem
open ModeSystem

set_option maxHeartbeats 1200000 in
theorem Domain.enstrophy_limit (h : Domain Ω Γ) (m : DirichletModes Ω)
    (l : VelocityInterpolation Ω K) (hν : 0 < ν) (hT : 0 ≤ T)
    (x : X Ω) (F : Lp (H Ω) 2 τ) (s : ℕ → Finset m.ι)
    (u : ℕ → Lp (X Ω) 2 τ) (v : Lp (X Ω) 2 τ)
    (hu : ForcedApproximation h m l ν (val Ω x) F s u) (σ : ℕ → ℕ)
    (hv : Tendsto (fun n => (val Ω).compLpL 2 τ (u (σ n))) atTop
      (𝓝 ((val Ω).compLpL 2 τ v))) :
    (∀ᵐ t ∂τ, ‖curl Ω (v t)‖^2 ≤ curlBudget ν T x F) ∧
    ∃ G : ℝ → H Ω, MemLp G 2 τ ∧ ∀ᵐ t ∂τ, DirichletGraph (curl Ω (v t)) (G t) := by
  choose A p hp using hu.1
  have hf := Lp.memLp F
  constructor
  · apply h.curl_bound_limit m (fun n => u (σ n)) v _ hv
    intro n
    filter_upwards [hp (σ n),ae_restrict_mem measurableSet_Icc] with t ht ht'
    rw [ht]
    exact (A (σ n)).enstrophy_bound x F (p (σ n)) hν hf t ht'
  · let G := fun n t => (A (σ n)).gradCurl ((p (σ n)).u t)
    have hg (n : ℕ) : ∀ᵐ t ∂τ, DirichletGraph (curl Ω (u (σ n) t)) (G n t) := by
      filter_upwards [hp (σ n)] with t ht
      rw [ht]
      exact (A (σ n)).curl_graph _
    exact h.gradient_limit (fun n => u (σ n)) v G hg
      (fun n => (A (σ n)).gradCurl_memLp x F (p (σ n)))
      (fun n => (A (σ n)).dissipation_bound x F (p (σ n)) hν hf hT) hv

end LocalizedBoundary
