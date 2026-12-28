module
public import SingleControl.ResetCouplingDrive
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A common schedule up to the beginning of injection -/
@[expose] public noncomputable section
namespace SingleControl.Injection
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Reset
open scoped Topology InnerProductSpace ContDiff
set_option maxHeartbeats 570000

variable {Ω Γ : Set Plane} {a b d r T s t η θ ε ζ R C M : ℝ}
  {ψ : Plane → ℝ} {x q : Scalar Ω} {F G : ℝ → H Ω}
  {D : Set (Drive Ω T)} {P : Set (Data Ω T)}

/-- The preparation takes place on [0,b]. The first interval [0,a]
is free. Every subsequent time slot ends at a prescribed mesh point. -/
structure Preparation (dom : Domain Ω Γ) (a b θ : ℝ) (P : Set (Data Ω T)) where
  start : 0 < a
  interval : a < b
  stop : b ≤ T
  count : ℕ
  positive : 0 < count
  tolerance : ℝ
  width : tolerance ∈ Ioo 0 ((b-a)/(count:ℝ))
  J : ℕ → Update Ω
  choices : ∀ k < count, if k = 0 then J k = recover dom else
    J k ∈ motions dom (Hamilton.motions Ω)
  viable : ∀ p ∈ P, ∃ q,
    Timed 1 a ((b-a)/count) tolerance J (initialData stop p) count q
  small : ∀ p ∈ P, ∀ q,
    Timed 1 a ((b-a)/count) tolerance J (initialData stop p) count q → ‖q‖ < θ

def Preparation.ends {dom : Domain Ω Γ} (u : Preparation dom a b θ P)
    (p : Data Ω T) (q : Scalar Ω) : Prop :=
  Timed 1 a ((b-a)/u.count) u.tolerance u.J (initialData u.stop p) u.count q

theorem prepare (dom : Domain Ω Γ) (ha : 0 < a) (hab : a < b) (hb : b ≤ T)
    (hc : IsCompact P) (hθ : 0 < θ) : Nonempty (Preparation dom a b θ P) := by
  have h := hamiltonian_reset dom zero_lt_one ha hab (hc.image (initialData_continuous hb)) hθ
  obtain ⟨n,hn,ρ,hρ,J,hJ,ht⟩ := h.exists
  exact ⟨ha,hab,hb,n,hn,ρ,hρ,J,hJ,
    fun p hp => (ht _ (mem_image_of_mem _ hp)).1,
    fun p hp => (ht _ (mem_image_of_mem _ hp)).2⟩

end SingleControl.Injection
