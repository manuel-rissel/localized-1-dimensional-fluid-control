module
public import SingleControl.InjectRadii
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # The cumulative matrix of actual endpoint packets -/
@[expose] public noncomputable section
namespace SingleControl.Injection
open Set MeasureTheory Filter SingleControl.Ages LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace
set_option maxHeartbeats 440000

variable {Ω Γ : Set Plane} {S M R K A B : ℝ} {x y : Scalar Ω}
  {F G J : ℝ → H Ω} {z w P : ℝ → Scalar Ω}

open scoped ContDiff
variable {r d ε : ℝ} {n : ℕ} {b : Fin n → ℝ → ℝ} {ψ : Plane → ℝ}
  {D : Set (Reset.Drive Ω d)}


variable {f u χ : Plane → ℝ} {V : Plane → Vec} {Dg : H Ω} {a : ℝ → ℝ} {σ L C : ℝ}


variable {s : Fin (n+1) → ℝ} {q : Fin (n+1) → Scalar Ω}

theorem ratio_entry (hr : 0 < r) (he : 0 < ε)
    (hb : ∀ i j, (i ≤ j → C*M*(s j/(K*s i)) ≤ ε^2) ∧
        (j < i → C*M*(K*s i/s j) ≤ ε^2))
    (hh : ∀ i j,
      (sample f (K*s i*r) (q j))^2 ≤ C*M*((K*s i*r)/(s j*r)) ∧
      (mass (q j)-sample f (K*s i*r) (q j))^2 ≤ C*M*((s j*r)/(K*s i*r)))
    (i j : Fin (n+1)) :
    |pairing (volume.restrict Ω) (probes f s K r) (columns q) i j -
      (if i ≤ j then mass (q j) else 0)| ≤ ε := by
  by_cases hi : i = 0
  · simp [hi,pairing,probes,columns,mass,he.le]
  have ht : pairing (volume.restrict Ω) (probes f s K r) (columns q) i j =
      sample f (K*s i*r) (q j) := by
    simp only [pairing,Matrix.of_apply,probes,ite_eq_right hi,columns,sample]
  rw [ht]
  apply le_of_sq_le_sq _ he.le
  rw [sq_abs]
  rcases le_or_gt i j with h|h
  · rw [ite_eq_left h,sub_sq_comm]
    have ha := (hh i j).2
    rw [mul_div_mul_right _ _ hr.ne'] at ha
    exact ha.trans ((hb i j).1 h)
  · rw [ite_eq_right h.not_ge,sub_zero]
    have ha := (hh i j).1
    rw [mul_div_mul_right _ _ hr.ne'] at ha
    exact ha.trans ((hb i j).2 h)

theorem cumulative_packets (dom : Domain Ω Γ) (hf : Depth Ω f)
    (hψ : ContDiff ℝ ∞ ψ) (hn : ∀ x ∈ frontier Ω, 0 ≤ ψ x)
    (hm : flux Ω ψ f ≠ 0) (ha : Window a) (n : ℕ) (A : ℝ) :
    ∃ K > 0, ∃ s : Fin (n+1) → ℝ, (∀ i, s i ∈ Ioc (0:ℝ) 1) ∧
      ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ q,
        Packets Ω ψ (fun j => earlier a (s j)) r q →
        let T := pairing (volume.restrict Ω) (probes f s K r) (columns q)
        T.det ≠ 0 ∧ ∀ v, ‖coefficients T (A • v)‖ ≤ B * ‖v‖ := by
  obtain ⟨M,hM,hs'⟩ := selected_heat dom hψ hn ha
  obtain ⟨L,hL,hl⟩ := lower_mass dom hψ hf hm hM
  obtain ⟨B,hB,ε,he,hε⟩ := stable_cumulative n A hL
  obtain ⟨C,hC,hc⟩ := sample_estimate (ψ := ψ) (M := M) dom hf
  obtain ⟨K,hK,s,hs,hb⟩ := radii n (mul_nonneg hC.le hM) he
  refine ⟨K,hK,s,hs,B,hB,?_⟩
  have hu := eventually_all.mpr (fun i => (shrink (hs i).1).eventually (hs'.and hl))
  have hv := eventually_all.mpr (fun i => (shrink (mul_pos hK (hs i).1)).eventually hc)
  filter_upwards [hu,hv,self_mem_nhdsWithin] with r hp hq hr'
  have hr : 0 < r := hr'
  intro q h
  obtain ⟨u,P,G,h₀,h₁,h₂,h₃⟩ := h
  have ht (j) : UnitHeat Ω ψ M (s j*r) (q j) := by
    rw [← h₃]
    exact (hp j).1 r hr _ (hs j) rfl u _ _ h₀ (h₁ j) (h₂ j)
  refine hε _ (fun j => mass (q j)) (fun j => (hp j).2 _ (ht j)) ?_
  exact ratio_entry hr he hb (fun i j => hq i _ (mul_pos (hs j).1 hr) _ (ht j))

end SingleControl.Injection
