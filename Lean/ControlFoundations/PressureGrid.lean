module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.Periodization

/-! # A connected open subset of the periodic exterior -/

@[expose] public section
noncomputable section
namespace ControlFoundations.PressureGrid
open Set Filter FlowAnalysis Periodization
open scoped Topology

local notation "P" => (ℝ × ℝ)
variable {a : ℝ}

/-- The parts of the horizontal and vertical corridors needed below. -/
def grid (a : ℝ) : Set P :=
  (Ioo a (1/2) ×ˢ univ) ∪ (univ ×ˢ Ioo a (1/2)) ∪
  (Ioo (-(1/2)) (-a) ×ˢ univ) ∪ (univ ×ˢ Ioo (-(1/2)) (-a))

theorem open_grid (a : ℝ) : IsOpen (grid a) :=
  (((isOpen_Ioo.prod isOpen_univ).union (isOpen_univ.prod isOpen_Ioo)).union
    (isOpen_Ioo.prod isOpen_univ)).union (isOpen_univ.prod isOpen_Ioo)

theorem connected_grid (hs : a < 1/10) : IsPreconnected (grid a) := by
  have h : (1:ℝ)/4 ∈ Ioo a (1/2) := ⟨by linarith,by norm_num⟩
  have hn : -(1:ℝ)/4 ∈ Ioo (-(1/2)) (-a) := ⟨by norm_num,by linarith⟩
  unfold grid
  refine IsPreconnected.union ((1:ℝ)/4,-(1:ℝ)/4) ?_ ?_ ?_ (isPreconnected_univ.prod isPreconnected_Ioo)
  · exact .inl (.inl ⟨h,trivial⟩)
  · exact ⟨trivial,hn⟩
  refine IsPreconnected.union (-(1:ℝ)/4,(1:ℝ)/4) ?_ ?_ ?_ (isPreconnected_Ioo.prod isPreconnected_univ)
  · exact .inr ⟨trivial,h⟩
  · exact ⟨hn,trivial⟩
  exact IsPreconnected.union ((1:ℝ)/4,(1:ℝ)/4) ⟨h,trivial⟩ ⟨trivial,h⟩
    (isPreconnected_Ioo.prod isPreconnected_univ) (isPreconnected_univ.prod isPreconnected_Ioo)

theorem collar {p : P} (h : a < ‖p‖) (h' : ‖p‖ < 1/2) : p ∈ grid a := by
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_lt_iff,abs_lt,abs_lt] at h'
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,lt_max_iff] at h
  rcases h with h|h
  · rcases lt_abs.mp h with h|h
    · exact .inl (.inl (.inl ⟨⟨h,h'.1.2⟩,trivial⟩))
    · exact .inl (.inr ⟨⟨h'.1.1, by linarith⟩,trivial⟩)
  · rcases lt_abs.mp h with h|h
    · exact .inl (.inl (.inr ⟨trivial,⟨h,h'.2.2⟩⟩))
    · exact .inr ⟨trivial,⟨h'.2.1,by linarith⟩⟩

theorem no_shift {x : ℝ} (hx : a < |x|) (hb : |x| < 1/2) (n : ℤ) :
    a < |x + (n:ℝ)| := by
  by_contra! h
  have hn : |(n:ℝ)| < 1 := by linarith [
    show |(n:ℝ)| ≤ |x+n| + |x| by simpa using abs_sub_le (x+n) 0 x]
  have hi : |n| < 1 := by exact_mod_cast hn
  have h0 : n = 0 := by rw [abs_lt] at hi; omega
  rw [h0, Int.cast_zero,add_zero] at h
  exact hx.not_ge h

theorem grid_off (ha : 0 < a) {p : P} (hp : p ∈ grid a) (n : Lattice) :
    a < ‖p + shift 1 n‖ := by
  have hx (h : a < |p.1|) (h' : |p.1| < 1/2) : a < ‖p + shift 1 n‖ := by
    apply lt_of_lt_of_le _ (norm_fst_le _)
    simpa [shift,Real.norm_eq_abs] using no_shift h h' n.1
  have hy (h : a < |p.2|) (h' : |p.2| < 1/2) : a < ‖p + shift 1 n‖ := by
    apply lt_of_lt_of_le _ (norm_snd_le _)
    simpa [shift,Real.norm_eq_abs] using no_shift h h' n.2
  rcases hp with (((⟨⟨h,k⟩,_⟩|⟨_,⟨h,k⟩⟩)|⟨⟨h,k⟩,_⟩)|⟨_,⟨h,k⟩⟩)
  · exact hx (lt_abs.mpr (.inl h)) (abs_lt.mpr ⟨by linarith [abs_nonneg p.1,le_abs_self p.1],k⟩)
  · exact hy (lt_abs.mpr (.inl h)) (abs_lt.mpr ⟨by linarith [abs_nonneg p.2,le_abs_self p.2],k⟩)
  · exact hx (lt_abs.mpr (.inr (by linarith))) (abs_lt.mpr ⟨h,by linarith⟩)
  · exact hy (lt_abs.mpr (.inr (by linarith))) (abs_lt.mpr ⟨h,by linarith⟩)

end ControlFoundations.PressureGrid
