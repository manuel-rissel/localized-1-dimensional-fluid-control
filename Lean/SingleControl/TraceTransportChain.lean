module
public import SingleControl.TraceTransportHeight
public import SingleControl.TraceTransportAvailable

/-! # Preserving the asymmetric primitive allowance over two cuts -/

@[expose] public noncomputable section
namespace SingleControl.TraceTransport
open Set Filter Topology LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff


open SingleControl.Reversal SingleControl.JointWall SingleControl.Bracket
open SingleControl.Cone.Rough SingleControl.Reset Planar.ArcControl
open SingleControl.SignedRealization SingleControl.Separate

variable {Ω Γ C D K : Set Plane} {c : Arcs Ω Γ} {p : Densities c}
  {dom : Domain Ω Γ} {Y : H Ω} {ψ χ : Plane → ℝ} {s z : Switched.Stream}
  {q q' : ℝ → ℝ} {I : Law p} {X Z : Plane → Plane}


open TransportBridge (Short)
variable {Q R : Scalar Ω →L[ℝ] Scalar Ω}
  {L L' η a b T : ℝ} {α β φ : ℝ → ℝ}

theorem join_windows (hα : TransportBridge.Window a b L (η/2) α)
    (hβ : TransportBridge.Window b T L' (η/2) β)
    (ha : 0 ≤ a) (hab : a ≤ b) (ht : b ≤ T) :
    TransportBridge.Window a T (L+L') η (α+β) := by
  have h := hα.piece.add hβ.piece ha hab ht
  rw [show -L + -L' = -(L+L') by ring,show L+η/2+(L'+η/2)=L+L'+η by ring] at h
  refine ⟨h,?_⟩
  intro t he
  have h₁ : Pulse.primitive α t ≤ η/2 := by
    rcases le_total t b with htb | htb
    · exact hα.upper _ ⟨he.1,htb⟩
    rw [hα.piece.post htb,← hα.piece.total]
    exact hα.upper _ ⟨ha.trans hab,le_rfl⟩
  have heq : Pulse.primitive (α+β) t = Pulse.primitive α t + Pulse.primitive β t := by
    simp only [Pulse.primitive,Pi.add_apply]
    rw [intervalIntegral.integral_add (hα.piece.smooth.continuous.intervalIntegrable _ _)
      (hβ.piece.smooth.continuous.intervalIntegrable _ _)]
  rw [heq]
  exact (add_le_add h₁ (hβ.upper t he)).trans_eq (add_halves η)

theorem successive (h : Short dom c Y φ Q L) (h' : Short dom c Y φ R L') :
    Short dom c Y φ (R.comp Q) (L+L') := by
  intro a d T η ε ha hd ht hη hε K _ _ _ X F
  obtain ⟨δ,hδ,hR⟩ := Metric.uniformContinuous_iff.mp R.uniformContinuous (ε/2)
    (half_pos hε)
  obtain ⟨r,hr,α,hα,V,hV⟩ := h ha hd ht (half_pos hη) hδ X F
  obtain ⟨s,hs,β,hβ,Z,hZ⟩ := h' (add_pos_of_pos_of_nonneg ha hr.1) (sub_pos.mpr hr.2)
    (show a+r+(d-r) ≤ T by linarith) (half_pos hη) (half_pos hε) V F
  have har : a ≤ a+r := le_add_of_nonneg_right hr.1
  have has : a+r ≤ a+r+s := le_add_of_nonneg_right hs.1
  refine ⟨r+s,⟨add_nonneg hr.1 hs.1,by linarith [hs.2]⟩,α+β,?_,Z,?_⟩
  · rw [← add_assoc]
    exact join_windows hα hβ ha.le har has
  intro k
  constructor
  · rw [← add_assoc]
    exact Acts.join hα.piece hβ.piece har has (hV k).1 (hZ k).1
  have h₁ := hR (show dist (V k) (Q (X k)) < δ by rw [dist_eq_norm]; exact (hV k).2)
  rw [dist_eq_norm] at h₁
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans_lt
    ((add_lt_add (hZ k).2 h₁).trans_eq (add_halves ε))

end SingleControl.TraceTransport
