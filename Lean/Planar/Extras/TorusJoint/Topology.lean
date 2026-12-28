module

public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.UniformSpace.HeineCantor
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Evaluation of paths on the closed time triangle

Joint continuity of a family of paths indexed by the starting time and
state yields continuity of its two-time evaluation. Compactness of the
closed triangle times the set of initial states gives uniformity along
the entire diagonal.
-/

@[expose] public noncomputable section
namespace Planar.Extras.TorusJoint

open Set

variable {X : Type*} [MetricSpace X] {T : ℝ}

/-- Evaluate at elapsed time. Values outside the parameter domain are immaterial. -/
def evalFlow (E : Icc (0 : ℝ) T → X → C(Icc (0 : ℝ) T, X)) (t s : ℝ) (x : X) : X :=
  if h : s ∈ Icc 0 T ∧ t - s ∈ Icc 0 T then E ⟨s, h.1⟩ x ⟨t - s, h.2⟩ else x

theorem evalFlow_apply (E : Icc (0 : ℝ) T → X → C(Icc (0 : ℝ) T, X)) {s t : ℝ}
    (hs : s ∈ Icc 0 T) (hd : t - s ∈ Icc 0 T) (x : X) :
    evalFlow E t s x = E ⟨s, hs⟩ x ⟨t - s, hd⟩ :=
  dite_eq_left ⟨hs, hd⟩

/-- Continuity includes the diagonal and both endpoints of the time interval. -/
theorem evalFlow_continuous {E : Icc (0 : ℝ) T → X → C(Icc (0 : ℝ) T, X)}
    (hE : Continuous (fun p : Icc (0 : ℝ) T × X => E p.1 p.2)) :
    ContinuousOn (fun p : ℝ × ℝ × X => evalFlow E p.2.1 p.1 p.2.2)
      {p | 0 ≤ p.1 ∧ p.1 ≤ p.2.1 ∧ p.2.1 ≤ T} := by
  let D : Set (ℝ × ℝ × X) := {p | 0 ≤ p.1 ∧ p.1 ≤ p.2.1 ∧ p.2.1 ≤ T}
  have hs (p : D) : p.val.1 ∈ Icc 0 T :=
    ⟨p.property.1, p.property.2.1.trans p.property.2.2⟩
  have hd (p : D) : p.val.2.1 - p.val.1 ∈ Icc 0 T :=
    ⟨sub_nonneg.mpr p.property.2.1, (sub_le_self _ p.property.1).trans p.property.2.2⟩
  have cs : Continuous (fun p : D => (⟨p.val.1, hs p⟩ : Icc 0 T)) :=
    continuous_subtype_val.fst.subtype_mk hs
  have cd : Continuous (fun p : D => (⟨p.val.2.1 - p.val.1, hd p⟩ : Icc 0 T)) :=
    (continuous_subtype_val.snd.fst.sub continuous_subtype_val.fst).subtype_mk hd
  apply continuousOn_iff_continuous_domRestrict.mpr
  have he := (hE.comp (cs.prodMk continuous_subtype_val.snd.snd)).eval cd
  exact he.congr (fun p => (evalFlow_apply E (hs p) (hd p) p.val.2.2).symm)

/-- Compare each point of the compact parameter set with the diagonal
point having the same starting time and the same initial state. -/
theorem compact_diagonal {S : ℝ → ℝ → X → X}
    (hi : ∀ s ∈ Icc 0 T, ∀ x, S s s x = x)
    (hc : ContinuousOn (fun p : ℝ × ℝ × X => S p.2.1 p.1 p.2.2)
      {p | 0 ≤ p.1 ∧ p.1 ≤ p.2.1 ∧ p.2.1 ≤ T}) :
    ∀ K : Set X, IsCompact K → ∀ ε : ℝ, 0 < ε →
      ∃ δ : ℝ, 0 < δ ∧ ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T → t - s < δ →
        ∀ x ∈ K, dist (S t s x) x < ε := by
  intro K hK ε hε
  let D := (Icc 0 T ×ˢ (Icc 0 T ×ˢ K)) ∩ {p : ℝ × ℝ × X | p.1 ≤ p.2.1}
  have hD : IsCompact D := (isCompact_Icc.prod (isCompact_Icc.prod hK)).inter_right
    (isClosed_le continuous_fst continuous_snd.fst)
  have hsub : D ⊆ {p : ℝ × ℝ × X | 0 ≤ p.1 ∧ p.1 ≤ p.2.1 ∧ p.2.1 ≤ T} :=
    fun _ hp => ⟨hp.1.1.1, hp.2, hp.1.2.1.2⟩
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff.mp
    (hD.uniformContinuousOn_of_continuous (hc.mono hsub)) ε hε
  refine ⟨δ, hδ, ?_⟩
  intro s t hs hst ht hd x hx
  have hs' : s ∈ Icc 0 T := ⟨hs, hst.trans ht⟩
  have hp : (s, t, x) ∈ D := ⟨⟨hs', ⟨hs.trans hst, ht⟩, hx⟩, hst⟩
  have hq : (s, s, x) ∈ D := ⟨⟨hs', hs', hx⟩, (show s ≤ s from le_rfl)⟩
  have hdist : dist (s, t, x) (s, s, x) < δ := by
    simp only [Prod.dist_eq, dist_self, Real.dist_eq t s, abs_of_nonneg (sub_nonneg.mpr hst),
      max_lt_iff]
    exact ⟨hδ, hd, hδ⟩
  simpa only [hi s hs' x] using hu _ hp _ hq hdist

end Planar.Extras.TorusJoint
