module
public import SingleControl.ConeBernstein

/-! # Finite positive sums in a closed cone -/

@[expose] public noncomputable section
namespace SingleControl.Cone
open Set MeasureTheory Filter
open scoped Topology ENNReal unitInterval
set_option maxHeartbeats 720000


namespace ClosedCone

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {S : Set X}

/-- All finite sums of generators with nonnegative coefficients,
including the empty sum. -/
def sums (S : Set X) : Set X :=
  {x | ∃ (n : ℕ) (u : Fin n → X) (c : Fin n → ℝ), (∀ i, u i ∈ S) ∧
    (∀ i, 0 ≤ c i) ∧ x = ∑ i, c i • u i}

theorem sums_zero : (0:X) ∈ sums S :=
  ⟨0,Fin.elim0,Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i,by simp⟩

theorem subset_sums : S ⊆ sums S := by
  intro x hx
  exact ⟨1,fun _ => x,fun _ => 1,fun _ => hx,fun _ => zero_le_one,by simp⟩

theorem sums_scale {x : X} {a : ℝ} (ha : 0 ≤ a) (hx : x ∈ sums S) :
    a • x ∈ sums S := by
  obtain ⟨n,u,c,hu,hc,rfl⟩ := hx
  refine ⟨n,u,fun i => a * c i,hu,fun i => mul_nonneg ha (hc i),?_⟩
  simp only [Finset.smul_sum,mul_smul]

theorem sums_add {x y : X} (hx : x ∈ sums S) (hy : y ∈ sums S) : x+y ∈ sums S := by
  obtain ⟨n,u,c,hu,hc,rfl⟩ := hx
  obtain ⟨m,v,d,hv,hd,rfl⟩ := hy
  refine ⟨n+m,Fin.append u v,Fin.append c d,?_,?_,?_⟩
  · intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa using hu j
    · simpa using hv j
  · intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa using hc j
    · simpa using hd j
  · rw [Fin.sum_univ_add]
    simp

def closureSums (S : Set X) : ClosedCone X where
  carrier := closure (sums S)
  zero := subset_closure sums_zero
  add := fun hx hy => map_mem_closure₂ continuous_add hx hy (fun _ h _ h' => sums_add h h')
  scale := fun ha hx => map_mem_closure (continuous_const.smul continuous_id) hx
    (fun _ h => sums_scale ha h)
  closed := isClosed_closure

/-- The universal construction is exactly the norm closure of finite
nonnegative linear combinations. -/
theorem generated_eq (S : Set X) : (generated S).carrier = closure (sums S) := by
  apply Subset.antisymm
  · exact fun _ h => h (closureSums S) (subset_sums.trans subset_closure)
  · apply closure_minimal _ (generated S).closed
    rintro _ ⟨n,u,c,hu,hc,rfl⟩ C hC
    exact C.sum (fun i => C.scale (hc i) (hC (hu i)))

theorem approximate {x : X} (hx : x ∈ (generated S).carrier) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (u : Fin n → X) (c : Fin n → ℝ), (∀ i, u i ∈ S) ∧
      (∀ i, 0 ≤ c i) ∧ ‖x - ∑ i, c i • u i‖ < ε := by
  rw [generated_eq] at hx
  obtain ⟨_,⟨n,u,c,hu,hc,rfl⟩,he⟩ := Metric.mem_closure_iff.mp hx ε hε
  exact ⟨n,u,c,hu,hc,by rwa [← dist_eq_norm]⟩

end ClosedCone

end SingleControl.Cone
