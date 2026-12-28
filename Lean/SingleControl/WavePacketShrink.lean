module
public import SingleControl.WavePacketSelector
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic.Linarith

/-! # Local weight tests and the necessity of persistence near the plateau -/
@[expose] public noncomputable section
namespace SingleControl.WavePacket
open Set Filter
open scoped Topology ContDiff

variable {U K : Set ℝ}

/-- Persistent ties and pointwise inequalities on K give a single open
neighbourhood on which the entire selector construction is valid. -/
theorem shrink_band {J : Type} [Fintype J] {w : J → ℝ → ℝ}
    (i₀ : J) (hu : IsOpen U) (hs : K ⊆ U) (hw : ∀ i, ContDiffOn ℝ ∞ (w i) U)
    (hn : ∀ t ∈ K, w i₀ t ≠ 0)
    (he : ∀ i, (∀ t ∈ K, ∀ᶠ u in 𝓝 t, w i u = w i₀ u) ∨ ∀ t ∈ K, w i t ≠ w i₀ t) :
    ∃ V, IsOpen V ∧ K ⊆ V ∧ V ⊆ U ∧ (∀ t ∈ V, w i₀ t ≠ 0) ∧
      ∀ i, EqOn (w i) (w i₀) V ∨ ∀ t ∈ V, w i t ≠ w i₀ t := by
  classical
  let tied (i : J) := ∀ t ∈ K, ∀ᶠ u in 𝓝 t, w i u = w i₀ u
  let B := {u | u ∈ U ∧ w i₀ u ≠ 0 ∧ ∀ i, (w i u = w i₀ u ↔ tied i)}
  refine ⟨interior B,isOpen_interior,?_,fun _ ht => (interior_subset ht : _ ∈ B).1,
    fun _ ht => (interior_subset ht : _ ∈ B).2.1,?_⟩
  · intro t ht
    have hU := hu.mem_nhds (hs ht)
    have hc (i : J) := (hw i).continuousOn.continuousAt hU
    have hp : ∀ᶠ u in 𝓝 t, ∀ i, (w i u = w i₀ u ↔ tied i) := by
      refine eventually_all.mpr fun i => ?_
      by_cases hi : tied i
      · exact (hi t ht).mono fun _ h => iff_of_true h hi
      · have hne := (he i).resolve_left hi t ht
        have h' := ((hc i).sub (hc i₀)).eventually_ne (sub_ne_zero.mpr hne)
        exact h'.mono fun _ h => iff_of_false (sub_ne_zero.mp h) hi
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [hU,(hc i₀).eventually_ne (hn t ht),hp] with u h₁ h₂ h₃
    exact ⟨h₁,h₂,h₃⟩
  · intro i
    by_cases hi : tied i
    · exact .inl fun _ ht => ((interior_subset ht : _ ∈ B).2.2 i).mpr hi
    · exact .inr fun _ ht h => hi (((interior_subset ht : _ ∈ B).2.2 i).mp h)

/-- If the conclusion is needed only on K, ties need only hold on K.
Represent each such tie by the reference weight outside K as well, then
shrink to preserve the strict inequalities. -/
theorem extend_ties {J : Type} [Fintype J] {w : J → ℝ → ℝ}
    (i₀ : J) (hu : IsOpen U) (hs : K ⊆ U) (hw : ∀ i, ContDiffOn ℝ ∞ (w i) U)
    (hn : ∀ t ∈ K, w i₀ t ≠ 0)
    (he : ∀ i, EqOn (w i) (w i₀) K ∨ ∀ t ∈ K, w i t ≠ w i₀ t) :
    ∃ (V : Set ℝ) (v : J → ℝ → ℝ), IsOpen V ∧ K ⊆ V ∧ V ⊆ U ∧
      (∀ i, EqOn (v i) (w i) K) ∧ (∀ i, ContDiffOn ℝ ∞ (v i) V) ∧
      (∀ t ∈ V, v i₀ t ≠ 0) ∧
      ∀ i, EqOn (v i) (v i₀) V ∨ ∀ t ∈ V, v i t ≠ v i₀ t := by
  classical
  let v (i : J) := if EqOn (w i) (w i₀) K then w i₀ else w i
  have href : v i₀ = w i₀ := by simp [v]
  have hv (i : J) : ContDiffOn ℝ ∞ (v i) U := by
    unfold v
    split <;> exact hw _
  have heq (i : J) : EqOn (v i) (w i) K := by
    unfold v
    split
    · exact EqOn.symm ‹_›
    · exact fun _ _ => rfl
  have hde (i : J) : (∀ t ∈ K, ∀ᶠ u in 𝓝 t, v i u = v i₀ u) ∨
      ∀ t ∈ K, v i t ≠ v i₀ t := by
    rw [href]
    by_cases hi : EqOn (w i) (w i₀) K
    · left
      rw [show v i = w i₀ by simp [v,hi]]
      exact fun _ _ => Eventually.of_forall fun _ => rfl
    · right
      rw [show v i = w i by simp [v,hi]]
      exact (he i).resolve_left hi
  obtain ⟨V,ho,hk,hi,hn',he'⟩ := shrink_band i₀ hu hs hv (by rwa [href]) hde
  exact ⟨V,v,ho,hk,hi,heq,fun i => (hv i).mono hi,hn',he'⟩

variable {v r χ : ℝ → ℝ} {t ε : ℝ}

/-- The obstruction concerns the requirement on all of U. If unequal
weights accumulate at a point on the plateau, any continuous scalar
response incurs uniform error at least one half. -/
theorem tie_obstruction (ht : t ∈ U) (he : v t = r t) (hχ : χ t = 1)
    (ha : t ∈ closure {u | u ∈ U ∧ v u ≠ r u}) {q : ℝ → ℝ} (hc : ContinuousAt q t)
    (hb : ∀ u ∈ U, |q u - (if v u = r u then χ u else 0)| ≤ ε) : 1 ≤ 2 * ε := by
  have hq : |q t| ≤ ε := by
    by_contra! h
    obtain ⟨u,hu,hu',hne⟩ := mem_closure_iff_nhds.mp ha {u | ε < |q u|}
      (hc.abs.eventually (lt_mem_nhds h))
    have h' := hb u hu'
    rw [ite_eq_right hne,sub_zero] at h'
    exact not_lt.mpr h' hu
  have h := hb t ht
  rw [ite_eq_left he,hχ] at h
  linarith [(abs_le.mp h).1,(abs_le.mp hq).2]

/-- Specialization to any finite polynomial with continuous
coefficients. The exponents may be chosen arbitrarily. -/
theorem polynomial_tie_obstruction (hu : IsOpen U) (ht : t ∈ U)
    (hv : ContinuousOn v U) (he : v t = r t) (hχ : χ t = 1)
    (ha : t ∈ closure {u | u ∈ U ∧ v u ≠ r u})
    {S : Finset ℕ} {a : ℕ → ℝ → ℝ} {m : ℕ → ℕ} (hs : ∀ i ∈ S, ContinuousOn (a i) U)
    (hb : ∀ u ∈ U, |(∑ i ∈ S, a i u * v u ^ m i) -
      (if v u = r u then χ u else 0)| ≤ ε) : 1 ≤ 2 * ε := by
  have hc : ContinuousOn (fun u => ∑ i ∈ S, a i u * v u ^ m i) U :=
    continuousOn_finsetSum S fun i hi => (hs i hi).mul (hv.pow (m i))
  exact tie_obstruction ht he hχ ha (hc.continuousAt (hu.mem_nhds ht)) hb

/-- A nonzero smooth weight tied to the constant one on the full closed
interval [1,2], and unequal immediately to its right. -/
def splittingWeight (t : ℝ) := 1 + Real.smoothTransition (t - 2)

theorem splittingWeight_properties :
    ContDiff ℝ ∞ splittingWeight ∧ (∀ t, 0 < splittingWeight t) ∧
    EqOn splittingWeight (fun _ => 1) (Icc 1 2) ∧
    (2 : ℝ) ∈ closure {u | u ∈ Ioo (0 : ℝ) 3 ∧ splittingWeight u ≠ 1} := by
  refine ⟨contDiff_const.add (Real.smoothTransition.contDiff.comp
    (contDiff_id.sub contDiff_const)),fun t =>
      add_pos_of_pos_of_nonneg one_pos (Real.smoothTransition.nonneg _),?_,?_⟩
  · intro t ht
    rw [splittingWeight,Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr ht.2),add_zero]
  · have h : (2 : ℝ) ∈ closure (Ioo (2 : ℝ) 3) := by
      rw [closure_Ioo (by norm_num : (2 : ℝ) ≠ 3)]
      exact ⟨le_rfl,by norm_num⟩
    refine closure_mono ?_ h
    intro u hu
    refine ⟨⟨by linarith [hu.1],hu.2⟩,?_⟩
    exact (lt_add_of_pos_right 1 (Real.smoothTransition.pos_of_pos (sub_pos.mpr hu.1))).ne'

theorem splittingWeight_obstruction (hχ : ∀ t ∈ Icc (1 : ℝ) 2, χ t = 1)
    {S : Finset ℕ} {a : ℕ → ℝ → ℝ} {m : ℕ → ℕ}
    (hs : ∀ i ∈ S, ContinuousOn (a i) (Ioo 0 3))
    (hb : ∀ u ∈ Ioo (0 : ℝ) 3, |(∑ i ∈ S, a i u * splittingWeight u ^ m i) -
      (if splittingWeight u = 1 then χ u else 0)| ≤ ε) : 1 ≤ 2 * ε := by
  obtain ⟨hv,_,he,ha⟩ := splittingWeight_properties
  have ht : (2 : ℝ) ∈ Icc 1 2 := ⟨by norm_num,le_rfl⟩
  exact polynomial_tie_obstruction (r := fun _ => 1) isOpen_Ioo
    (show (2 : ℝ) ∈ Ioo 0 3 from ⟨by norm_num,by norm_num⟩)
    hv.continuous.continuousOn (he ht) (hχ 2 ht) ha hs hb

end SingleControl.WavePacket
