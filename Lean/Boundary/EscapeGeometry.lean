module
public import Boundary.TimedArc
public import Boundary.WallDistance

/-!
# Excluding the reversal pulse along reference paths

Trace the endpoint back to the last section separated from the fluid
by half of the escape distance, or to time zero if there is no such
section. A nearby wall point carrying the pulse would take the path
outside that neighbourhood within the escape time. If less time remains,
the endpoint must lie close to the wall instead.
-/

@[expose] public section
namespace LocalizedBoundary
open Set Spatial Metric MeasureTheory Filter
open scoped ContDiff

variable {Ω Γ : Set Plane} {V : ℝ → Plane → Vec} {g : TimedFlow V}
  {S : ℝ} {f : ℝ → Plane → ℝ}

private theorem last_section {T : ℝ} (ht : 0 ≤ T) (m : ℝ)
    {p : ℝ → Plane} (hc : Continuous p) :
    ∃ a ∈ Icc 0 T, (a = 0 ∨ m ≤ infDist (p a) (closure Ω)) ∧
      ∀ t ∈ Ioc a T, infDist (p t) (closure Ω) < m := by
  let K := Icc 0 T ∩ {t | m ≤ infDist (p t) (closure Ω)}
  have hk : IsCompact K := isCompact_Icc.inter_right
    (isClosed_le continuous_const ((continuous_infDist_pt _).comp hc))
  by_cases hn : K.Nonempty
  · obtain ⟨a,ha,hmax⟩ := hk.exists_isMaxOn hn continuous_id.continuousOn
    refine ⟨a,ha.1,Or.inr ha.2,?_⟩
    intro t h
    exact lt_of_not_ge fun h' => h.1.not_ge (hmax ⟨⟨ha.1.1.trans h.1.le,h.2⟩,h'⟩)
  · refine ⟨0,left_mem_Icc.mpr ht,Or.inl rfl,?_⟩
    intro t h
    exact lt_of_not_ge fun h' => hn ⟨t,Ioc_subset_Icc_self h,h'⟩

/-- A uniform escape time and distance give a common reversal geometry
for all observation times in the prescribed interval. -/
theorem Escape.geometry (dom : Domain Ω Γ)
    (hv : ContDiff ℝ ∞ (fun p : ℝ × Plane => V p.1 p.2)) (hS : 0 < S)
    (he : Escape Ω g S f) : ReversalGeometry Ω S V f := by
  obtain ⟨L,hL,harcs⟩ := g.arcs dom hv hS
  obtain ⟨H,hH,hmove⟩ := g.stability dom hS
  obtain ⟨h,m,hh,hm,hex⟩ := he
  refine ⟨L,min (m/2) (m/2/H),H,hL,lt_min (half_pos hm) (div_pos (half_pos hm) hH),hH.le,?_⟩
  intro q _ hq
  obtain ⟨hq₁,hq₂⟩ := lt_min_iff.mp hq
  have hwidth : H*q < m/2 := (lt_div_iff₀' hH).mp hq₂
  have sees (T : ℝ) (ht : T ∈ Icc 0 S) (x : Plane) (hx : x ∈ Ω)
      (hend : H*q < infDist x (frontier Ω) ∨ T = S) :
      Sees Ω V T 0 f x 0 0 L q := by
    have hc : Continuous (fun t => g.move T t x) :=
      g.smooth.continuous.comp ((continuous_const.prodMk continuous_id).prodMk continuous_const)
    obtain ⟨a,ha,hstart,hnear⟩ := last_section (Ω := Ω) ht.1 (m/2) hc
    refine ⟨a,_,harcs T ht x hx a ha,?_,?_⟩
    · rcases hstart with ha₀ | hsep
      · refine Or.inl ⟨ha₀,?_⟩
        filter_upwards [Lp.coeFn_zero (E := ℝ) 2 (volume.restrict Ω)] with y hy
        intro _
        rw [show (0 : Scalar Ω) y = 0 from hy]
        simp
      · right
        intro y hy
        rw [add_zero]
        exact hq₁.le.trans (hsep.trans ((infDist_le_dist_of_mem (subset_closure hy)).trans
          ((dist_comm _ _).le.trans (spatial_distance _ _))))
    intro t htime y hy hclose
    suffices f (a+t) y = 0 by simp [this]
    by_contra hn
    have hsT : a+t ≤ T := by linarith only [htime.2]
    have hs : a+t ∈ Icc 0 S := ⟨add_nonneg ha.1 htime.1,hsT.trans ht.2⟩
    obtain ⟨hfin,hout,hfar⟩ := hex (a+t) hs y hy hn
    have gap (r : ℝ) (hr : r ∈ Icc 0 S) :
        dist (g.move T r x) (g.move (a+t) r y) < H*q :=
      (hmove T ht x hx (a+t) hs r hr y hy).trans_lt (mul_lt_mul_of_pos_left hclose hH)
    rcases le_or_gt (a+t+h) T with hfull | hshort
    · have hr : a+t+h ∈ Ioc a T :=
        ⟨by linarith only [htime.1,hh],hfull⟩
      have hdist := (gap _ ⟨add_nonneg hs.1 hh.le,hfin⟩).trans hwidth
      rw [dist_comm] at hdist
      exact (lt_irrefl m) (hfar.trans_lt (infDist_le_infDist_add_dist.trans_lt
        ((add_lt_add (hnear _ hr) hdist).trans_eq (add_halves m))))
    · have hi := hend.resolve_right (fun h => hshort.not_ge (hfin.trans_eq h.symm))
      have hdist := (gap T ht).trans hi
      rw [g.identity,dist_comm] at hdist
      exact hout T ⟨hsT,hshort.le⟩ (dom.wall_ball hx hdist)
  exact ⟨fun T ht x hx h => sees T ht x hx (Or.inl h),
    fun x hx => sees S (right_mem_Icc.mpr hS.le) x hx (Or.inr rfl)⟩

end LocalizedBoundary
