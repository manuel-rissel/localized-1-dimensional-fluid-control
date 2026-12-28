module
public import Boundary.Reading
import Boundary.VectorEquiv

/-!
# Exact readings imply uniform estimates for nearby labels

For each fixed reference arc, the initial point lies either in the fluid
or outside its closure. At the wall the arc either stays away or has one
contact. In each case the closed set of unacceptable readings is compact
and has positive distance from the arc. Including the label parameter
in the compact set gives one radius for all the readings.
-/

@[expose] public noncomputable section
namespace LocalizedBoundary
open Set MeasureTheory Filter Spatial
open scoped Topology

/-- An open condition on the zeros of a continuous discrepancy holds
whenever the discrepancy is sufficiently small on a compact set. -/
private theorem near_zeros {A : Type*} [TopologicalSpace A] {K : Set A}
    (hK : IsCompact K) {D : A → Vec} (hD : ContinuousOn D K)
    (p : A → Prop) (hp : IsOpen {w | p w}) (hz : ∀ w ∈ K, D w = 0 → p w) :
    ∃ r : ℝ, 0 < r ∧ ∀ w ∈ K, ‖D w‖ < r → p w := by
  by_cases hn : (K ∩ {w | p w}ᶜ).Nonempty
  · obtain ⟨w,hw,hm⟩ := (hK.inter_right hp.isClosed_compl).exists_isMinOn hn
      (hD.norm.mono inter_subset_left)
    refine ⟨‖D w‖,norm_pos_iff.mpr (fun he => hw.2 (hz w hw.1 he)),?_⟩
    intro y hy hlt
    by_contra he
    exact hlt.not_ge (hm (show y ∈ K ∩ {w | p w}ᶜ from ⟨hy,he⟩))
  · refine ⟨1,one_pos,?_⟩
    intro w hw _
    by_contra he
    exact hn ⟨w,hw,he⟩

/-- A compact continuous family of prescribed inlet values can be
read to any common tolerance along arcs with unique wall contacts. -/
theorem exact_labels {Ω Γ : Set Plane} (dom : Domain Ω Γ) {S : ℝ}
    {V : ℝ → Plane → Vec} {q : TestSpace Ω} {P : Type*} [MetricSpace P] [CompactSpace P]
    {f : P → ℝ → Plane → ℝ}
    (hf : Continuous (fun s : (ℝ × Plane) × P => f s.2 s.1.1 s.1.2))
    {k : ℕ → Scalar Ω} (p : ℕ → P)
    (h : ExactRead S V q (fun n => f (p n)) k) :
    LabelGeometry S V q (fun n => f (p n)) k := by
  filter_upwards [h] with x hx
  obtain ⟨a,L,z,harc,hread⟩ := hx
  intro η hη
  have hz : ContinuousOn z (Icc 0 (S-a)) := by
    simpa only [uIcc_of_le (sub_nonneg.mpr harc.2.1)] using harc.2.2.2.1.continuousOn
  have hv : Continuous vector := vectorEquiv.continuous
  have hstart : ContinuousOn (fun y => vector y - z 0) (closure Ω) :=
    (hv.sub continuous_const).continuousOn
  let K := Icc 0 (S-a) ×ˢ frontier Ω
  have hc := dom.bounded.isCompact_closure
  have hK : IsCompact K :=
    isCompact_Icc.prod (hc.of_isClosed_subset isClosed_frontier frontier_subset_closure)
  have hd : ContinuousOn (fun s : ℝ × Plane => vector s.2 - z s.1) K :=
    (hv.comp continuous_snd).continuousOn.sub
      (hz.comp continuous_fst.continuousOn (fun _ h => h.1))
  rcases hread with ⟨ha,⟨y₀,_,hy₀,hk⟩,haway⟩ | ⟨hout,t₀,_,y₀,_,_,huniq,hk⟩
  · -- The old value persists and there is no contact.
    let g := representative Ω q
    have hg : Continuous g := (representative_represents q).1.continuous
    obtain ⟨r,hr,hinit⟩ := near_zeros hc hstart (fun y => |g y-g y₀| < η)
      (isOpen_lt (hg.sub continuous_const).abs continuous_const) (by
        intro y _ he
        have hyy : y = y₀ := vectorEquiv.injective ((sub_eq_zero.mp he).trans hy₀.symm)
        simpa [hyy] using hη)
    obtain ⟨s,hs,hwall⟩ := near_zeros hK hd (fun _ => False) (by simp)
      (fun w hw he => haway _ hw.1 _ hw.2 (sub_eq_zero.mp he))
    refine ⟨L,min r s,harc.2.2.1,lt_min hr hs,fun n => ⟨a,z,harc,.inl ⟨ha,?_⟩,?_⟩⟩
    · filter_upwards [ae_restrict_mem dom.isOpen.measurableSet,
        (representative_represents q).2.2.2] with y hy he
      intro hl
      rw [← he,hk n]
      exact (hinit y (subset_closure hy) (lt_min_iff.mp hl).1).le
    · intro t ht y hy hl
      exact (hwall (t,y) ⟨ht,hy⟩ (lt_min_iff.mp hl).2).elim
  · -- The arc starts outside the closure and crosses at (t₀,y₀).
    obtain ⟨r,hr,hinit⟩ := near_zeros hc hstart (fun _ => False) (by simp)
      (fun y hy he => hout y hy (sub_eq_zero.mp he))
    have hd' : ContinuousOn (fun s : (ℝ × Plane) × P => vector s.1.2 - z s.1.1)
        (K ×ˢ univ) :=
      hd.comp continuous_fst.continuousOn (fun _ h => h.1)
    have he : Continuous (fun w : (ℝ × Plane) × P =>
        f w.2 (a + w.1.1) w.1.2 - f w.2 (a + t₀) y₀) :=
      (hf.comp (show Continuous (fun w : (ℝ × Plane) × P =>
        ((a + w.1.1,w.1.2),w.2)) by fun_prop)).sub
        (hf.comp (show Continuous (fun w : (ℝ × Plane) × P =>
          ((a + t₀,y₀),w.2)) by fun_prop))
    obtain ⟨s,hs,hwall⟩ := near_zeros (hK.prod isCompact_univ) hd'
      (fun w => |f w.2 (a + w.1.1) w.1.2 - f w.2 (a + t₀) y₀| < η)
      (isOpen_lt he.abs continuous_const) (by
        intro w hw heq
        obtain ⟨ht,hy⟩ := huniq _ hw.1.1 _ hw.1.2 (sub_eq_zero.mp heq)
        simpa [ht,hy] using hη)
    refine ⟨L,min r s,harc.2.2.1,lt_min hr hs,fun n => ⟨a,z,harc,.inr ?_,?_⟩⟩
    · intro y hy
      exact (min_le_left _ _).trans (le_of_not_gt (hinit y (subset_closure hy)))
    · intro t ht y hy hl
      rw [hk n]
      exact (hwall ((t,y),p n) ⟨⟨ht,hy⟩,mem_univ _⟩ (lt_min_iff.mp hl).2).le

end LocalizedBoundary
