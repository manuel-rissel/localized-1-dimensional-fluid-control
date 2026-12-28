module
public import SingleControl.UniformPeriodicReach

/-! # Shortening pulse runs and uniform propagation across free gaps -/

@[expose] public noncomputable section
namespace SingleControl.UniformPeriodic
open Set Filter MeasureTheory FlowAnalysis ControlFoundations ControlFoundations.Registry
open ControlFoundations.ForcedEvolution (phase)
open ControlFoundations.PhysicalObservations (realization realization_realize physical)
open PhysicalPhaseSpace (smoothStates solenoidalFields mem_smoothStates_iff)
open RealSmoothSobolev (SmoothField realize smooth periodic)
open TorusSobolev (Sobolev)
open UniformReturn
open scoped Topology ContDiff
attribute [local irreducible] TorusSobolev.HasOrder
variable {ν T R B M t d a b c l L : ℝ} {x y z : X} {F G : ℝ → L2}
variable {ι : Type} [Fintype ι] {W : ι → X} {u v : ℝ → ι → ℝ → ℝ}
  {f g : Family l L R T}

theorem compact_ends (hl : 0 < l) (hle : l ≤ L) (hd : d ∈ Ioc 0 T) (M R : ℝ) :
    ∃ K : Set X, IsCompact K ∧ ∀ {ν a b x y F}, ν ∈ Icc l L → Window T a b →
      d ≤ b-a → Input T F → ‖x‖ ≤ M → cost T F ≤ R → End ν a b F x y → y ∈ K := by
  obtain ⟨K,hK,h⟩ := compact_delay hl hle hd (period * M) R
  refine ⟨K,hK,?_⟩
  rintro ν a b x y F hν hab ht hf hx hc ⟨u,hu,he⟩
  have hb := (sub_le_self b hab.1).trans hab.2.2
  have hi : ‖view x‖ ≤ period * M := by
    rw [norm_view]
    exact mul_le_mul_of_nonneg_left hx period_pos.le
  obtain ⟨z,hz,hz'⟩ := h hν (sub_pos.mpr hab.2.1) hb (hf.shift hab) hi
    ((hf.shift_cost hab).trans hc) hu _ (right_mem_Icc.mpr ht)
  exact injective_view (hz'.trans he) ▸ hz

theorem idle_bound (hl : 0 < l) (hle : l ≤ L) (hT : 0 < T) (R M : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {a b}, Window T a b → ∀ q : Parameters l L R T, ∀ x y : X,
      ‖x‖ ≤ M → dist (idle hl a b q x) (idle hl a b q y) ≤ C * dist x y := by
  obtain ⟨C,hC,h⟩ := uniform_bound hl hle hT (period * M) ((R/period)^2)
  refine ⟨C,hC,?_⟩
  intro a b hab q x y hx
  obtain ⟨u,hu,ex⟩ := idle_end hl hab q x
  obtain ⟨v,hv,ey⟩ := idle_end hl hab q y
  have hb := (sub_le_self b hab.1).trans hab.2.2
  have hi : ‖view x‖ ≤ period * M := by
    rw [norm_view]
    exact mul_le_mul_of_nonneg_left hx period_pos.le
  have hd := sub_pos.mpr hab.2.1
  have hw := h q.band hd hb (q.input.shift hab) hi
    ((q.input.shift_cost hab).trans q.bound) hu hv _ (right_mem_Icc.mpr hd.le)
  rw [ex,ey,dist_view,dist_view,mul_left_comm C period] at hw
  exact (mul_le_mul_iff_right₀ period_pos).mp hw

theorem earlier (hl : 0 < l) (hle : l ≤ L) (hab : Window T a b)
    (hf : f ∈ reach W l L R T a b) (K : Set X) (hK : IsCompact K) (M : ℝ) :
    ∃ N : Set X, IsCompact N ∧ ∀ δ : ℝ, 0 < δ →
      ∃ s ∈ Ioo a b, b-s < δ ∧ ∃ g ∈ reach W l L R T a s,
        ∀ α : ℝ, |α| ≤ M → ∀ q : Parameters l L R T, ∀ x ∈ K,
        g α q x ∈ N ∧ f α q x = idle hl s b q (g α q x) := by
  obtain ⟨u,hu,hf⟩ := hf
  obtain ⟨B,hB⟩ := drive_bound W hu (hab.1.trans (hab.2.1.le.trans hab.2.2)) M R (l := l) (L := L)
  obtain ⟨C,hC⟩ := hK.isBounded.exists_norm_le
  obtain ⟨p,r,hp,hpr,hr,he⟩ := hu
  have hd : r-a ∈ Ioc 0 T :=
    ⟨sub_pos.mpr (hp.trans hpr),(sub_le_self r hab.1).trans (hr.le.trans hab.2.2)⟩
  obtain ⟨N,hN,hn⟩ := compact_ends hl hle hd C B
  refine ⟨N,hN,fun δ hδ => ?_⟩
  obtain ⟨s,hs,hs'⟩ := exists_between (max_lt hr (sub_lt_self b hδ))
  obtain ⟨hrs,hsδ⟩ := max_lt_iff.mp hs
  have has := hp.trans (hpr.trans hrs)
  have hw : Window T a s := ⟨hab.1,has,hs'.le.trans hab.2.2⟩
  have ht : Window T s b := ⟨hab.1.trans has.le,hs',hab.2.2⟩
  have hu : Commands a s u := ⟨p,r,hp,hpr,hrs,he⟩
  obtain ⟨g,hg⟩ := acts hl W hw hu (L := L) (R := R)
  refine ⟨s,⟨has,hs'⟩,by linarith, g,⟨_,hu,hg⟩,?_⟩
  intro α hα q x hx
  have hi := drive_mem q W hu α
  refine ⟨hn q.band hw (sub_le_sub_right hrs.le _) hi (hC x hx) (hB α hα q) (hg α q x),?_⟩
  apply (hf α q x).unique _ (hl.trans_le q.band.1) hab hi
  refine (hg α q x).merge ((idle_end hl ht q _).congr ?_) has hs'
  intro t h
  have hz : ∀ i, u α i t = 0 := fun i => he.off α i (fun h' =>
    (hrs.le.trans h.1).not_gt h'.2)
  simp [drive,hz]

end SingleControl.UniformPeriodic
