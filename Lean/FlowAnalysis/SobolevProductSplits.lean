module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.SobolevProduct

@[expose] public section

/-!
# Exact Leibniz splits for actual smooth quotient products

The list retains multiplicity: repeated directions produce the appropriate
binomial coefficients by repeated entries. Each derivative is assigned to
exactly one factor. There is exactly one split with no derivative on the
left factor, corresponding to the transport term used in energy cancellation.
-/

noncomputable section

namespace FlowAnalysis.SobolevProductSplits

open TorusSmooth SobolevProduct

def wordSplits : List (Fin 2) → List (List (Fin 2) × List (Fin 2))
  | [] => [([], [])]
  | j :: js => (wordSplits js).map (fun lr => (j :: lr.1, lr.2)) ++
      (wordSplits js).map (fun lr => (lr.1, j :: lr.2))

theorem wordSplits_length (js : List (Fin 2)) : (wordSplits js).length = 2 ^ js.length := by
  induction js with
  | nil => rfl
  | cons j js ih => simp [wordSplits, ih, pow_succ, Nat.mul_two]

theorem wordSplits_lengths (js : List (Fin 2)) (lr : List (Fin 2) × List (Fin 2))
    (h : lr ∈ wordSplits js) : lr.1.length + lr.2.length = js.length := by
  induction js generalizing lr with
  | nil =>
    simp only [wordSplits, List.mem_singleton] at h
    subst lr
    rfl
  | cons j js ih =>
    simp only [wordSplits, List.mem_append, List.mem_map] at h
    rcases h with ⟨⟨l, r⟩, h, rfl⟩ | ⟨⟨l, r⟩, h, rfl⟩
    · have hh := ih (l, r) h
      change l.length + r.length = js.length at hh
      change l.length + 1 + r.length = js.length + 1
      omega
    · have hh := ih (l, r) h
      change l.length + r.length = js.length at hh
      change l.length + (r.length + 1) = js.length + 1
      omega

/-- This equality includes uniqueness with multiplicity of the leading term. -/
theorem wordSplits_filter_left_empty (js : List (Fin 2)) :
    (wordSplits js).filter (fun lr => lr.1.isEmpty) = [([], js)] := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    simp only [wordSplits, List.filter_append, List.filter_map, Function.comp_def,
      List.isEmpty_cons, List.filter_false, List.map_nil, List.nil_append]
    rw [ih]
    rfl

def nonleadingSplits (js : List (Fin 2)) : List (List (Fin 2) × List (Fin 2)) :=
  (wordSplits js).filter (fun lr => !lr.1.isEmpty)

theorem nonleadingSplits_mem (js : List (Fin 2)) (lr : List (Fin 2) × List (Fin 2))
    (h : lr ∈ nonleadingSplits js) : lr ∈ wordSplits js := (List.mem_filter.mp h).1

theorem nonleadingSplits_left_pos (js : List (Fin 2)) (lr : List (Fin 2) × List (Fin 2))
    (h : lr ∈ nonleadingSplits js) : 0 < lr.1.length := by
  have hh := (List.mem_filter.mp h).2
  cases hl : lr.1 with
  | nil => simp [hl] at hh
  | cons a l => simp

theorem nonleadingSplits_lengths (js : List (Fin 2)) (lr : List (Fin 2) × List (Fin 2))
    (h : lr ∈ nonleadingSplits js) : lr.1.length + lr.2.length = js.length :=
  wordSplits_lengths js lr (nonleadingSplits_mem js lr h)

theorem nonleadingSplits_length_le (js : List (Fin 2)) :
    (nonleadingSplits js).length ≤ 2 ^ js.length := by
  rw [← wordSplits_length]
  exact List.length_filter_le _ _

/-- Exact expansion of actual derivative words in the genuine L² space,
proved solely from the physical Leibniz rule and actual additive embedding. -/
theorem derivativeWord_componentProduct_expansion (u v : SmoothVector) (j : Fin 2)
    (js : List (Fin 2)) :
    vectorL2 (vectorDerivativeWord (componentProduct u v j) js) =
      ((wordSplits js).map (fun lr =>
        vectorL2 (componentProduct (vectorDerivativeWord u lr.1)
          (vectorDerivativeWord v lr.2) j))).sum := by
  induction js generalizing u v with
  | nil => simp only [wordSplits, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero]; rfl
  | cons i js ih =>
    rw [vectorDerivativeWord_cons, coordinateDerivative_componentProduct,
      vectorDerivativeWord_add, vectorL2_add, ih, ih]
    simp only [wordSplits, List.map_append, List.sum_append, List.map_map, Function.comp_def]
    rfl

end FlowAnalysis.SobolevProductSplits
