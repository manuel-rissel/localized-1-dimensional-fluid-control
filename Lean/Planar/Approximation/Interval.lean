module

public import Planar.Approximation.Signals

/-! # Reading smooth control dependence on [0,T] -/

@[expose] public noncomputable section
namespace Planar.Approximation
open Set Filter
open scoped Topology ContDiff

variable {ι Q : Type} [TopologicalSpace Q] {a b T : ℝ}
  {α : Q → ι → ℝ → ℝ}

/-- Dependence in the ordinary C∞ topology of the closed time interval:
each derivative on that interval varies continuously in the sup norm.
The functions themselves are the compactly supported controls on ℝ. -/
structure SignalsOn (T a b : ℝ) (α : Q → ι → ℝ → ℝ) : Prop where
  smooth : ∀ p i, ContDiff ℝ ∞ (α p i)
  support : ∀ p i, tsupport (α p i) ⊆ Icc a b
  continuous : ∀ i n, ∃ g : C(Q,C(Icc (0:ℝ) T,ℝ)), ∀ p t,
    g p t = iteratedDeriv n (α p i) t

/-- No regularity in the parameter outside the physical time interval
has to be postulated. Away from the common support every jet vanishes. -/
theorem SignalsOn.extend (h : SignalsOn T a b α) (ha : 0 < a) (hb : b < T) :
    Signals a b α := by
  refine ⟨h.smooth,h.support,fun i n => continuous_iff_continuousAt.mpr ?_⟩
  intro z
  by_cases ht : z.2 ∈ Ioo (0:ℝ) T
  · obtain ⟨g,hg⟩ := h.continuous i n
    let j : Ioo (0:ℝ) T → Icc (0:ℝ) T := fun t => ⟨t,Ioo_subset_Icc_self t.property⟩
    have hj : Continuous j := continuous_subtype_val.subtype_mk _
    have hc : Continuous (fun y : Q × Ioo (0:ℝ) T => g y.1 (j y.2)) :=
      (g.continuous.comp continuous_fst).eval (hj.comp continuous_snd)
    have hy : ContinuousOn (fun y : Q × ℝ => iteratedDeriv n (α y.1 i) y.2)
        (Prod.snd ⁻¹' Ioo 0 T) := by
      rw [continuousOn_iff_continuous_domRestrict]
      have he : Continuous (fun p : ↥(Prod.snd ⁻¹' Ioo (0:ℝ) T : Set (Q × ℝ)) =>
          (p.val.1,(⟨p.val.2,p.property⟩ : Ioo 0 T))) :=
        continuous_subtype_val.fst.prodMk (continuous_subtype_val.snd.subtype_mk _)
      exact (hc.comp he).congr (fun p => hg _ _)
    exact (hy z ht).continuousAt ((isOpen_Ioo.preimage continuous_snd).mem_nhds ht)
  have hz : z.2 ∈ (Icc a b)ᶜ := fun h' => ht (Icc_subset_Ioo ha hb h')
  apply (continuousAt_const (y := (0:ℝ))).congr
  filter_upwards [(isClosed_Icc.isOpen_compl.preimage continuous_snd).mem_nhds hz] with y hy
  have hy' : y.2 ∉ tsupport (iteratedFDeriv ℝ n (α y.1 i)) :=
    fun h' => hy (h.support y.1 i (tsupport_iteratedFDeriv_subset n h'))
  rw [iteratedDeriv_eq_iteratedFDeriv,image_eq_zero_of_notMem_tsupport hy']
  rfl

/-- Equivalence with the strict supremum in (3.5). We take the supremum
in the extended nonnegative reals, so unbounded errors cannot pass the
test and the empty parameter set has supremum zero. -/
theorem uniform_tolerance_iff {V : Type}
    (R : ℝ → (Q → ι → ℝ → ℝ) → Q → V → Prop) (e : Q → V → ℝ) :
    (∀ γ : ℝ, 0 < γ → ∃ a ∈ Ioo 0 b, ∃ α : Q → ι → ℝ → ℝ,
      SignalsOn T a b α ∧ ∀ p, ∃ v, R a α p v ∧ e p v < γ) ↔
    (∀ γ : ℝ, 0 < γ → ∃ a ∈ Ioo 0 b, ∃ α : Q → ι → ℝ → ℝ,
      SignalsOn T a b α ∧ ∃ v : Q → V, (∀ p, R a α p (v p)) ∧
        (⨆ p, ENNReal.ofReal (e p (v p))) < ENNReal.ofReal γ) := by
  constructor
  · intro h γ hγ
    obtain ⟨a,ha,α,hα,h⟩ := h _ (half_pos hγ)
    choose v hv he using h
    refine ⟨a,ha,α,hα,v,hv,lt_of_le_of_lt (iSup_le fun p =>
      ENNReal.ofReal_le_ofReal (he p).le) ?_⟩
    exact (ENNReal.ofReal_lt_ofReal_iff hγ).mpr (half_lt_self hγ)
  intro h γ hγ
  obtain ⟨a,ha,α,hα,v,hv,he⟩ := h γ hγ
  exact ⟨a,ha,α,hα,fun p => ⟨v p,hv p,(ENNReal.ofReal_lt_ofReal_iff hγ).mp
    (lt_of_le_of_lt (le_iSup (fun q => ENNReal.ofReal (e q (v q))) p) he)⟩⟩

end Planar.Approximation
