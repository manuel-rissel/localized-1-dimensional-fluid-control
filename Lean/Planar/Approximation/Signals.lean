module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.MathlibImports

/-! # Smooth control coefficients in a common closed time window -/

@[expose] public noncomputable section
namespace Planar.Approximation
open Set
open scoped ContDiff

variable {ι Q : Type} [TopologicalSpace Q] {a b T : ℝ}
  {α : Q → ι → ℝ → ℝ}

/-- We use the zero extensions to the line. Joint continuity of each
derivative is the compact-open smooth topology on a common window. -/
structure Signals (a b : ℝ) (α : Q → ι → ℝ → ℝ) : Prop where
  smooth : ∀ p i, ContDiff ℝ ∞ (α p i)
  support : ∀ p i, tsupport (α p i) ⊆ Icc a b
  joint : ∀ i n, Continuous (fun z : Q × ℝ => iteratedDeriv n (α z.1 i) z.2)

namespace Signals
variable (h : Signals a b α)
include h

theorem admissible (ha : 0 < a) (hb : b < T) (p : Q) (i : ι) :
    ContDiff ℝ ∞ (α p i) ∧ HasCompactSupport (α p i) ∧ tsupport (α p i) ⊆ Ioo 0 T :=
  ⟨h.smooth p i,isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (h.support p i),
    (h.support p i).trans (Icc_subset_Ioo ha hb)⟩

theorem off (p : Q) (i : ι) {t : ℝ} (ht : t ∉ Ioo a b) : α p i t = 0 := by
  have hi := interior_maximal ((subset_tsupport _).trans (h.support p i))
    (h.smooth p i).continuous.isOpen_support
  rw [interior_Icc] at hi
  exact Function.notMem_support.mp (fun h' => ht (hi h'))

theorem value (i : ι) : Continuous (fun z : Q × ℝ => α z.1 i z.2) := by
  simpa only [iteratedDeriv_zero] using h.joint i 0

theorem slope (i : ι) : Continuous (fun z : Q × ℝ => deriv (α z.1 i) z.2) := by
  simpa only [iteratedDeriv_one] using h.joint i 1

theorem load [Fintype ι] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (W : ι → E) (d : ℝ) :
    Continuous (fun z : Q × ℝ => ∑ i, α z.1 i (d+z.2) • W i) :=
  continuous_finsetSum _ fun i _ => ((h.value i).comp
    (continuous_fst.prodMk (continuous_const.add continuous_snd))).smul continuous_const

end Signals
end Planar.Approximation
