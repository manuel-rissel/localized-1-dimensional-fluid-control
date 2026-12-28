module
public import SingleControl.ClockFamilies
public import SingleControl.Bumps
public import SingleControl.ConeSignals
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Excluding finitely many switching times and choosing a unit refund pulse -/
@[expose] public noncomputable section
namespace SingleControl.Joint.Trim
open Filter Set MeasureTheory Function SingleControl.Pulse
open scoped Topology ContDiff

structure Hole (S : Finset ℝ) (ε : ℝ) where
  U : Set ℝ
  small : volume U < ENNReal.ofReal ε
  u : ℝ → ℝ
  smooth : ContDiff ℝ ∞ u
  bound : ∀ t, u t ∈ Icc 0 1
  supp : support u = U
  avoids : Disjoint (tsupport (1-u)) (S : Set ℝ)

theorem hole (S : Finset ℝ) {ε : ℝ} (he : 0 < ε) : Nonempty (Hole S ε) := by
  obtain ⟨U,hU,ho,hs⟩ := (S : Set ℝ).exists_isOpen_lt_of_lt (μ := volume) (ENNReal.ofReal ε)
    (by rw [S.finite_toSet.measure_zero]; exact ENNReal.ofReal_pos.mpr he)
  obtain ⟨V,hv,hi,hcl⟩ := normal_exists_closure_subset S.finite_toSet.isClosed ho hU
  obtain ⟨u,hc,hb,hu,h1⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤) ho isClosed_closure hcl
  refine ⟨⟨U,hs,u,hc,(fun t => hb (mem_range_self t)),hu,?_⟩⟩
  have hh : tsupport (1-u) ⊆ Vᶜ := by
    refine closure_minimal ?_ hv.isClosed_compl
    intro t ht h
    exact ht (sub_eq_zero.mpr ((h1 t).mp (subset_closure h)).symm)
  exact Set.disjoint_left.mpr fun _ hx hy => hh hx (hi hy)

structure Refund (S : Finset ℝ) (T b : ℝ) where
  f : ℝ → ℝ
  smooth : ContDiff ℝ ∞ f
  compact : HasCompactSupport f
  supp : tsupport f ⊆ Ioo 0 b \ (S : Set ℝ)
  mass : primitive f T = 1
  norm : (∫ t : ℝ, ‖f t‖) = 1

theorem refund (S : Finset ℝ) {T b : ℝ} (hb : b ∈ Ioo 0 T) : Nonempty (Refund S T b) := by
  obtain ⟨x,hx,hs⟩ := (Set.Ioo_infinite hb.1).exists_notMem_finite S.finite_toSet
  obtain ⟨j,hj⟩ := (Ages.narrow (s := x) ((isOpen_Ioo.sdiff S.finite_toSet.isClosed).mem_nhds
    (show x ∈ Ioo 0 b \ (S : Set ℝ) from ⟨hx,hs⟩))).exists
  refine ⟨⟨Ages.pulse j x, (Ages.window _ _).contDiff_normed,
    (Ages.window _ _).hasCompactSupport_normed, hj,?_,?_⟩⟩
  · have h : tsupport (Ages.pulse j x) ⊆ Ioc 0 T :=
      fun _ ht => ⟨(hj ht).1.1, ((hj ht).1.2.trans hb.2).le⟩
    rw [primitive,intervalIntegral.integral_of_le (hb.1.trans hb.2).le,
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun t ht =>
        image_eq_zero_of_notMem_tsupport (fun hh => ht (h hh)))]
    exact (Ages.window _ _).integral_normed
  · simp_rw [Ages.pulse,Real.norm_of_nonneg ((Ages.window j x).nonneg_normed _)]
    exact (Ages.window _ _).integral_normed

end SingleControl.Joint.Trim

