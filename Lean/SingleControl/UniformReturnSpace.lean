module
public import SingleControl.UniformReturnDirection
import Mathlib.Tactic.Linarith

/-! # Closed linear space of uniform translations -/

@[expose] public noncomputable section
namespace SingleControl.UniformReturn
open Set Filter Metric
open scoped Topology
variable {X R : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {T a b c M ε : ℝ} {K : Set X} {z : X}

variable {P : Clock X R T} {f g : Sheet X R}

def space (P : Clock X R T) : Submodule ℝ X where
  carrier := {z | Direction P z}
  zero_mem' := by
    intro a b _ K _ M _ f hf _
    simpa using (covered_of_mem (K := K) (M := M) hf)
  add_mem' := by
    intro v w hv hw a b hab K hK M hM f hf A
    have ht := (hv hab K hK M hM hf A).add_direction hab hK hM hw A
    simpa only [smul_add,add_assoc] using ht
  smul_mem' := by
    intro c v hv a b hab K hK M hM f hf A
    have ht := hv hab K hK M hM hf (A * ContinuousMap.const ℝ c)
    simpa only [ContinuousMap.mul_apply,ContinuousMap.const_apply,smul_smul] using ht

theorem mem_space : z ∈ space P ↔ Available P z := available_iff.symm

theorem Covered.jump (h : Covered P a b K M f) (hab : Window T a b)
    (hK : IsCompact K) (hM : 0 < M) (hz : z ∈ space P) (A : C(ℝ,ℝ)) :
    Covered P a b K M (fun α q x => f α q x + A α • z) :=
  h.add_direction hab hK hM hz A

theorem closed_space (P : Clock X R T) : IsClosed (space P : Set X) := by
  apply isClosed_of_closure_subset
  intro z hz
  apply mem_space.mpr
  intro K hK M ε hM he
  obtain ⟨v,hv,hzv⟩ := Metric.mem_closure_iff.mp hz _ (div_pos (half_pos he) hM)
  obtain ⟨δ,hδ,hv'⟩ := (mem_space.mp hv) K hK M _ hM (half_pos he)
  refine ⟨δ,hδ,?_⟩
  intro a b hab hδ'
  obtain ⟨f,hf,hf'⟩ := hv' a b hab hδ'
  refine ⟨f,hf,?_⟩
  intro α hα q x hx
  refine (dist_triangle _ _ _).trans_lt ((add_lt_add (hf' α hα q x hx) ?_).trans_eq
    (add_halves ε))
  rw [dist_add_left,dist_comm,dist_eq_norm,← smul_sub,norm_smul,Real.norm_eq_abs,
    ← dist_eq_norm]
  exact (mul_le_mul_of_nonneg_right hα dist_nonneg).trans_lt ((lt_div_iff₀' hM).mp hzv)

omit [NormedSpace ℝ X] in
theorem Clock.bounded (hab : Window T a b) (hg : g ∈ P.reach a b)
    (hK : IsCompact K) (hM : 0 < M) :
    ∃ C : ℝ, 0 < C ∧ ∀ α : ℝ, |α| ≤ M → ∀ q : R, ∀ x ∈ K, ‖g α q x‖ ≤ C := by
  obtain ⟨L,hL,hcut⟩ := P.earlier hab hg K hK M hM
  obtain ⟨δ,hδ,hshort⟩ := P.short L hL 1 zero_lt_one
  obtain ⟨s,hs,hδ',u,_,hu⟩ := hcut δ hδ
  obtain ⟨B,hB⟩ := hL.exists_bound_of_continuousOn continuousOn_id
  have hsb : Window T s b := ⟨hab.1.trans hs.1.le,hs.2,hab.2.2⟩
  refine ⟨max (1+B) 1,lt_max_of_lt_right zero_lt_one,?_⟩
  intro α hα q x hx
  obtain ⟨he,ht⟩ := hu α hα q x hx
  rw [ht]
  have hh := hshort s b hsb hδ' q _ he
  exact ((norm_le_norm_sub_add _ _).trans
    (add_le_add (by rw [← dist_eq_norm]; exact hh.le) (hB _ he))).trans (le_max_left _ _)

omit [NormedSpace ℝ X] in
theorem Covered.bounded (h : Covered P a b K M f) (hab : Window T a b)
    (hK : IsCompact K) (hM : 0 < M) :
    ∃ C : ℝ, 0 < C ∧ ∀ α : ℝ, |α| ≤ M → ∀ q : R, ∀ x ∈ K, ‖f α q x‖ ≤ C := by
  obtain ⟨g,hg,ht⟩ := h 1 zero_lt_one
  obtain ⟨C,hC,hg'⟩ := Clock.bounded hab hg hK hM
  refine ⟨1+C,by linarith,?_⟩
  intro α hα q x hx
  refine (norm_le_norm_sub_add _ _).trans (add_le_add ?_ (hg' α hα q x hx))
  rw [← dist_eq_norm,dist_comm]
  exact (ht α hα q x hx).le

omit [NormedSpace ℝ X] in
theorem Covered.free (h : Covered P a b K M f) (hab : Window T a b) (hbc : Window T b c)
    (hK : IsCompact K) (hM : 0 < M) :
    Covered P a c K M (fun α q x => P.idle b c q (f α q x)) := by
  obtain ⟨C,hC,ht⟩ := h.bounded hab hK hM
  intro ε he
  obtain ⟨δ,hδ,hcont⟩ := P.uniform hbc C ε hC he
  obtain ⟨g,hg,hg'⟩ := h δ hδ
  refine ⟨_,P.merge hab hbc hg (P.free hbc),?_⟩
  intro α hα q x hx
  rw [dist_comm]
  apply hcont q _ _ (ht α hα q x hx)
  rw [dist_comm]
  exact hg' α hα q x hx

end SingleControl.UniformReturn
