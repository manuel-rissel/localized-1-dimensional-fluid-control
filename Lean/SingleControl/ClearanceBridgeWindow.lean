module
public import SingleControl.TransportBridgeScale
public import SingleControl.SignedRealizationWalk

/-! # Control of the positive side of a cut primitive -/

@[expose] public noncomputable section
namespace SingleControl.ClearanceBridge
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff Topology InnerProductSpace

open Planar.ArcControl SingleControl.Cone.Rough SingleControl.JointWall SingleControl.Wall SingleControl.Reset

variable {Ω Γ : Set Plane} {ν T a b t d η ε L : ℝ} {c : Arcs Ω Γ} {p : Densities c}
  {α β φ : ℝ → ℝ} {dom : Domain Ω Γ} {Y : H Ω} {K : Type} [TopologicalSpace K]

open SingleControl.TransportBridge SingleControl.SignedRealization

variable {I : Law p} {m : Cut.OutwardLift p Y} {l v : Cut.Passage Ω}

theorem negative (hβ : Control d d β) (hL : 0 < L) {δ : ℝ}
    (hδ : 0 < δ) (hδb : δ ≤ b) (hbd : b ≤ d)
    (hz : Pulse.primitive β d = Pulse.primitive (Cut.signal L b δ) d)
    (hp : ∀ t, |Pulse.primitive β t - Pulse.primitive (Cut.signal L b δ) t| < η) :
    Window 0 d L η β := by
  refine ⟨negative_piece hβ hL hδ hδb hbd hz hp,?_⟩
  intro t _
  have h := (abs_lt.mp (hp t)).2
  have hu := (Cut.signal_primitive hL.le hδ hδb t).2
  exact (sub_lt_iff_lt_add.mp h).le.trans (add_le_of_nonpos_right hu)

theorem shift (h : Window 0 d L η α) (ha : 0 ≤ a) (hd : 0 < d) :
    Window a (a+d) L η (delay a α) := by
  refine ⟨h.piece.shift ha hd,?_⟩
  intro t ht
  have hp : Pulse.primitive (delay a α) t = Pulse.primitive α (t-a) := by
    have hc := h.piece.smooth.continuous
    have hz := h.piece.prior le_rfl (sub_le_self 0 ha)
    unfold Pulse.primitive at *
    unfold JointWall.delay
    rw [intervalIntegral.integral_comp_sub_right,
      ← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ 0)
        (hc.intervalIntegrable 0 _),intervalIntegral.integral_symm 0 (0-a),hz,neg_zero,zero_add]
  rw [hp]
  rcases le_total t a with hta | hta
  · rw [h.piece.prior le_rfl (sub_nonpos.mpr hta),← h.piece.prior le_rfl le_rfl]
    exact h.upper _ ⟨le_rfl,hd.le⟩
  exact h.upper _ ⟨sub_nonneg.mpr hta,sub_le_iff_le_add'.mpr ht.2⟩

theorem prepend (hα : Admissible b a (η/2) α) (hβ : Window b T L (η/2) β)
    (ha : 0 ≤ a) (hab : a ≤ b) (ht : b ≤ T) :
    Window a T L η (α+β) := by
  have hp := Piece.of_admissible hα
  have h := hp.add hβ.piece ha hab ht
  rw [zero_add,show η/2+(L+η/2)=L+η by linarith only] at h
  refine ⟨h,?_⟩
  intro t he
  have h₁ : Pulse.primitive α t ≤ η/2 := by
    rcases le_total t b with htb | htb
    · exact (le_abs_self _).trans (hp.bound _ ⟨he.1,htb⟩)
    rw [hp.post htb,← hp.total]
    exact (le_abs_self _).trans (hp.bound _ ⟨ha.trans hab,le_rfl⟩)
  have h₂ := hβ.upper t he
  have heq : Pulse.primitive (α+β) t = Pulse.primitive α t + Pulse.primitive β t := by
    simp only [Pulse.primitive,Pi.add_apply]
    rw [intervalIntegral.integral_add (hα.smooth.continuous.intervalIntegrable _ _)
      (hβ.piece.smooth.continuous.intervalIntegrable _ _)]
  rw [heq]
  exact (add_le_add h₁ h₂).trans_eq (add_halves η)

/-- A balanced prefix followed by an outflow pulse retains the upper
primitive bound independently of the prescribed negative total. -/
theorem extend (h : Signed.Links dom c Y φ l v)
    (hk : Short dom c Y φ (l.operator dom.isOpen) L) :
    Short dom c Y φ (v.operator dom.isOpen) L := by
  intro a d T η ε ha hd ht hη he K _ _ _ X F
  obtain ⟨r,hr,α,hα,U,hU⟩ := h T a (d/2) (η/2) (ε/2) ha (half_pos hd)
    (by linarith only [ht,hd]) (half_pos hη) (half_pos he) K X F
  have har := add_pos_of_pos_of_nonneg ha hr.1
  obtain ⟨s,hs,β,hβ,Z,hZ⟩ := hk har (half_pos hd) (by linarith only [hr.2,ht] : a+r+d/2 ≤ T)
    (half_pos hη) (half_pos he) U F
  have h₁ := le_add_of_nonneg_right (a := a) hr.1
  have h₂ := le_add_of_nonneg_right (a := a+r) hs.1
  refine ⟨r+s,⟨add_nonneg hr.1 hs.1,by linarith only [hr.2,hs.2]⟩,
    α+β,by rw [← add_assoc]; exact prepend hα hβ ha.le h₁ h₂,Z,?_⟩
  intro k
  rw [← add_assoc]
  exact ⟨(hU k).1.join (Piece.of_admissible hα) hβ.piece h₁ h₂ (hZ k).1,
    (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans_lt
      ((add_lt_add (hZ k).2 (hU k).2).trans_eq (add_halves ε))⟩

end SingleControl.ClearanceBridge
