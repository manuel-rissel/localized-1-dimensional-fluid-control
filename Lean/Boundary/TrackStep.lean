module
public import Boundary.TrackSafe
public import Boundary.VorticityLift
import Mathlib.Tactic.Linarith

/-!
# Reading the scalar on a tracked cycle

A surviving trajectory keeps its starting value. If it meets the wall,
the last contact determines the value. A nonzero entry must belong to
the first pulse and to the open inlet, so it lies in the set of labels
used to define the switched scalar.
-/
@[expose] public noncomputable section

variable [spatialPair : LocalizedBoundary.GatePair]

namespace LocalizedBoundary.Switched
open Spatial Set

variable {Ω Γ : Set Plane} {c : Chart Ω Γ} {X Y : Plane → Plane} {A d : ℝ}
  {p : Pair X Y A} {γ : ℝ → Plane}

theorem CycleTrack.old_value (h : CycleTrack p d γ) (ho : IsOpen Ω) (hd : 0 < d)
    (hj : p.Jacobian c d) (inside : ∀ t ∈ Icc 0 3, γ t ∈ Ω)
    (a : Plane → ℝ) (s : ℝ) (f : Plane → ℝ) :
    (p.stage ho hd hj).step c a s f (γ 3) = f (γ 0) := by
  have hs := (h.safe_iff hd (r := 0) ⟨le_rfl,zero_lt_one⟩ Ω).mpr
    (fun t ht => inside t ⟨ht.1.le,ht.2⟩)
  rw [travel_zero] at hs
  rw [h.finish]
  exact (p.stage ho hd hj).on_old c a s f
    (show γ 0 ∈ (p.stage ho hd hj).K from ⟨inside 0 ⟨le_rfl,by norm_num⟩,hs⟩)

omit spatialPair in
private theorem CycleTrack.identify_label (h : CycleTrack p d γ) (ho : IsOpen Ω)
    (hd : 0 < d) {r : ℝ} (hr : r ∈ Ioo (0:ℝ) 3) (hout : γ r ∉ Ω)
    (inside : ∀ t ∈ Ioc r 3, γ t ∈ Ω) {x y : ℝ} (hy : y ∈ Ioc (1:ℝ) 2)
    (hx : x ∈ p.sectionSet c d y)
    (he : (p.path d x (Pair.wall c y)).finish = γ 3) :
    travel r = x ∧ γ r = c.ξ y := by
  have hoff := Pair.off_domain ho c hy
  have hx' : x ∈ Ioo (0:ℝ) (5/4) := by
    refine ⟨hx.1.1,lt_of_le_of_ne hx.1.2 ?_⟩
    intro heq
    have hz := hx.2.2.1 0 ⟨le_rfl,by positivity⟩
    apply hoff
    simpa [Pair.path,heq,p.α.identity,p.β.identity] using hz
  obtain ⟨t,ht,het⟩ := travel_surj hx'
  have hz := h.last_of_landing hd (Ioo_subset_Icc_self ht) (z := Pair.wall c y)
    (by rw [het]; exact he)
  have hin := (h.safe_iff hd (Ioo_subset_Ico_self ht) Ω).mp
    (by rw [hz,het]; exact hx.2)
  have hrt : r = t := by
    apply le_antisymm
    · exact le_of_not_gt fun htr => hout (hin r ⟨htr,hr.2.le⟩)
    · refine le_of_not_gt fun htr => hoff ?_
      rw [← hz]
      exact inside t ⟨htr,ht.2.le.trans (by norm_num)⟩
  rw [hrt]
  exact ⟨het,hz.trans (Pair.wall_eq c y hy)⟩

private theorem CycleTrack.retained (h : CycleTrack p d γ) (ho : IsOpen Ω) (hd : 0 < d)
    (hj : p.Jacobian c d) (l : VorticityLift c) {r : ℝ} (ht : γ r ∈ frontier Ω)
    (inside : ∀ t ∈ Ioc r 3, γ t ∈ Ω) {a : Plane → ℝ} {S : ℝ}
    (ha : tsupport a ⊆ Ioo 0 S ×ˢ Ioo (1/2) (3/4)) {s : ℝ}
    (hne : a (s,travel r) * l.ζ (γ r) ≠ 0) : γ 3 ∈ (p.stage ho hd hj).R := by
  obtain ⟨ha',hl⟩ := mul_ne_zero_iff.mp hne
  have hr := inflow_support Profiles.ρ_smooth Profiles.ρ_support.subset Profiles.ρ_mass ha s
    (subset_tsupport _ (show r ∈ Function.support (fun t => a (s,displacement Profiles.ρ t))
      from ha'))
  have hx : travel r ∈ Ioo (1/2:ℝ) (3/4) := (ha (subset_tsupport a ha')).2
  have hw : γ r ∈ c.ξ '' Icc (1:ℝ) 4 := by_contra fun hn => hl (l.outer _ ht hn)
  obtain ⟨y,hy,he⟩ := hw
  have hy₀ : y ∈ Ioo (0:ℝ) 5 := ⟨by linarith [hy.1],by linarith [hy.2]⟩
  have hy' : y ∈ Ioo (1:ℝ) 2 := by
    by_contra hn
    apply hl
    rw [← he,l.inlet y hy₀,GatePair.trace_off y hn,zero_div]
  have hyw : Pair.wall c y = γ r := (Pair.wall_eq c y (Ioo_subset_Ioc_self hy')).trans he
  have hs : travel r ∈ p.sectionSet c d y := by
    refine ⟨⟨by linarith [hx.1],by linarith [hx.2]⟩,?_⟩
    rw [hyw]
    exact (h.safe_iff hd (Ioo_subset_Ico_self hr) Ω).mpr inside
  refine ⟨(y,travel r),⟨Ioo_subset_Ioc_self hy',hs⟩,?_⟩
  change (p.path d (travel r) (Pair.wall c y)).finish = γ 3
  rw [hyw]
  exact (h.finish_from (Ioo_subset_Icc_self hr)).symm

theorem CycleTrack.entry_value (h : CycleTrack p d γ) (ho : IsOpen Ω) (hd : 0 < d)
    (hj : p.Jacobian c d) (l : VorticityLift c) {r : ℝ} (hr : r ∈ Ioo (0:ℝ) 3)
    (ht : γ r ∈ frontier Ω) (inside : ∀ t ∈ Ioc r 3, γ t ∈ Ω)
    {a : Plane → ℝ} {S : ℝ} (ha : tsupport a ⊆ Ioo 0 S ×ˢ Ioo (1/2) (3/4))
    (s : ℝ) (f : Plane → ℝ) :
    (p.stage ho hd hj).step c a s f (γ 3) = a (s,travel r) * l.ζ (γ r) := by
  have hout : γ r ∉ Ω := by simpa [ho.interior_eq] using ht.2
  by_cases hn : γ 3 ∈ (p.stage ho hd hj).R
  · rw [(p.stage ho hd hj).on_new c a s f hn]
    let i := p.inflow ho hd hj
    have hyx := i.back_labels (show γ 3 ∈ i.R from hn)
    have he := i.hit_back (show γ 3 ∈ i.R from hn)
    let y := (i.back (γ 3)).1
    let x := (i.back (γ 3)).2
    have hy : y ∈ Ioc (1:ℝ) 2 := hyx.1
    obtain ⟨hx,hz⟩ := h.identify_label ho hd hr hout inside (c := c) (x := x) hy hyx.2 he
    change inletCurl c y * a (s,x) = _
    have hy₀ : y ∈ Ioo (0:ℝ) 5 := ⟨by linarith [hy.1],by linarith [hy.2]⟩
    rw [hx,hz,l.inlet y hy₀,inletCurl,mul_comm]
  have hold : γ 3 ∉ (p.stage ho hd hj).old := by
    rintro ⟨z,hz,he⟩
    have heq : z = γ 0 := (p.F d).injective (he.trans h.finish)
    subst z
    have hs : p.safe Ω d (travel 0) (γ 0) := by rw [travel_zero]; exact hz.2
    exact hout ((h.safe_iff hd (r := 0) ⟨le_rfl,zero_lt_one⟩ Ω).mp hs r ⟨hr.1,hr.2.le⟩)
  have hzero : a (s,travel r) * l.ζ (γ r) = 0 := by
    by_contra hne
    exact hn (h.retained ho hd hj l ht inside ha hne)
  simp [Stage.step,indicator_of_notMem hold,indicator_of_notMem hn,hzero]

end LocalizedBoundary.Switched
