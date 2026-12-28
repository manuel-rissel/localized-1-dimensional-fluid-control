module
public import SingleControl.Packets
import Mathlib.Analysis.Calculus.MeanValue

/-! # A monotone ratio excludes two exceptional inlets

On an interval where the trace does not vanish, lack of overlap forces a
plateau. If the trace is odd, the reflected interval also avoids its zeros.
For a bad inlet the quotient between reflected points is then constant
on the initial interval. We compare two points instead of differentiating
the quotient. This also works if its derivative vanishes on a large set.
-/

@[expose] public noncomputable section
namespace SingleControl.Inlet
open Set Filter Planar.ArcControl LocalizedBoundary.Spatial
open scoped Topology ContDiff

variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p q : Densities c}
  {φ : ℝ → ℝ} {a b : ℝ}

/-- The two inlet conditions that exclude a parity obstruction independently
of the outlet and ensure overlap. -/
def InletTest (p : Densities c) (φ : ℝ → ℝ) : Prop :=
  Overlap p φ ∧ ¬ ((∀ y, p.u (c.L-y) = p.u y) ∧ (∀ y, φ (c.L-y) = -φ y))

theorem test_of_moment (hφ : Trace c φ) (hm : moment p φ ≠ 0) : InletTest p φ :=
  ⟨overlap_of_moment p hφ hm, fun h => hm (moment_of_parity p h.1 h.2)⟩

theorem Trace.interval (hφ : Trace c φ) (hn : φ ≠ 0) :
    ∃ a b : ℝ, a < b ∧ Ioo a b ⊆ Ioo 0 c.L ∩ Function.support φ := by
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hn
  have hu : x ∈ Function.support φ := hx
  have hi : x ∈ Ioo 0 c.L := by_contra fun h => hx (hφ.off x h)
  obtain ⟨a,b,hab,hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (inter_mem (isOpen_Ioo.mem_nhds hi) (hφ.smooth.continuous.isOpen_support.mem_nhds hu))
  exact ⟨a,b,hab.1.trans hab.2,hs⟩

theorem plateau_of_no_overlap (hf : ¬ Overlap p φ)
    (hs : Ioo a b ⊆ Ioo 0 c.L ∩ Function.support φ) :
    ∀ x ∈ Ioo a b, ∀ y ∈ Ioo a b, p.u x = p.u y := by
  obtain ⟨d,hd⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo
    (p.smooth_u.differentiable (by simp)).differentiableOn (by
      intro x hx
      exact by_contra fun h => hf ⟨x,(hs hx).1,mul_ne_zero (hs hx).2 h⟩)
  exact fun _ hx _ hy => (hd _ hx).trans (hd _ hy).symm

private theorem reflected {x : ℝ} (hx : x ∈ Ioo 0 c.L) : c.L - x ∈ Ioo 0 c.L :=
  ⟨sub_pos.mpr hx.2, sub_lt_self _ hx.1⟩

private theorem bad_ratio (hf : ¬ InletTest p φ) (ho : ∀ y, φ (c.L-y) = -φ y)
    (hs : Ioo a b ⊆ Ioo 0 c.L ∩ Function.support φ)
    {x y : ℝ} (hx : x ∈ Ioo a b) (hy : y ∈ Ioo a b) :
    p.u x * p.u (c.L-y) = p.u y * p.u (c.L-x) := by
  by_cases h : Overlap p φ
  · have he : ∀ z, p.u (c.L-z) = p.u z :=
      by_contra fun hn => hf ⟨h,fun he => hn he.1⟩
    rw [he,he,mul_comm]
  · have hs' : Ioo (c.L-b) (c.L-a) ⊆ Ioo 0 c.L ∩ Function.support φ := by
      intro z hz
      have hm := hs (show c.L - z ∈ Ioo a b from
        ⟨by linarith [hz.2],by linarith [hz.1]⟩)
      have hne : φ (c.L-z) ≠ 0 := hm.2
      rw [ho,neg_ne_zero] at hne
      exact ⟨by simpa using reflected hm.1,hne⟩
    have he := plateau_of_no_overlap h hs' (c.L-y)
      ⟨sub_lt_sub_left hy.2 _,sub_lt_sub_left hy.1 _⟩ (c.L-x)
      ⟨sub_lt_sub_left hx.2 _,sub_lt_sub_left hx.1 _⟩
    rw [plateau_of_no_overlap h hs _ hx _ hy,he]
private theorem monotone_test (hφ : Trace c φ) (hn : φ ≠ 0)
    (hm : StrictMonoOn (p.u / q.u) (Ioo 0 c.L)) :
    InletTest p φ ∨ InletTest q φ := by
  obtain ⟨a,b,hab,hs⟩ := hφ.interval hn
  obtain ⟨x,hxa,hxb⟩ := exists_between hab
  obtain ⟨y,hxy,hyb⟩ := exists_between hxb
  have hx : x ∈ Ioo a b := ⟨hxa,hxb⟩
  have hy : y ∈ Ioo a b := ⟨hxa.trans hxy,hyb⟩
  have xi := (hs hx).1
  have yi := (hs hy).1
  have h := hm xi yi hxy
  simp only [Pi.div_apply] at h
  by_contra! hb
  by_cases ho : ∀ y, φ (c.L-y) = -φ y
  · have hr := hm (reflected yi) (reflected xi) (sub_lt_sub_left hxy _)
    simp only [Pi.div_apply] at hr
    have hlt := mul_lt_mul h hr.le (div_pos (p.in_pos _ (reflected yi))
      (q.in_pos _ (reflected yi))) (div_pos (p.in_pos _ yi) (q.in_pos _ yi)).le
    rw [div_mul_div_comm,div_mul_div_comm,bad_ratio hb.1 ho hs hx hy,
      bad_ratio hb.2 ho hs hx hy] at hlt
    exact lt_irrefl _ hlt
  · have hp : ¬ Overlap p φ := fun h => hb.1 ⟨h,fun he => ho he.2⟩
    have hq : ¬ Overlap q φ := fun h => hb.2 ⟨h,fun he => ho he.2⟩
    rw [plateau_of_no_overlap hp hs _ hx _ hy,plateau_of_no_overlap hq hs _ hx _ hy] at h
    exact lt_irrefl _ h

/-- For either direction of strict monotonicity and every nonzero smooth
trace, one inlet passes both the overlap and the parity tests. -/
theorem monotone_ratio (hφ : Trace c φ) (hn : φ ≠ 0)
    (hm : StrictMonoOn (p.u / q.u) (Ioo 0 c.L) ∨ StrictAntiOn (p.u / q.u) (Ioo 0 c.L)) :
    InletTest p φ ∨ InletTest q φ := by
  rcases hm with h|h
  · exact monotone_test hφ hn h
  · apply Or.symm
    apply monotone_test hφ hn
    intro x hx y hy hxy
    have hr := h hx hy hxy
    simp only [Pi.div_apply] at hr ⊢
    rw [div_lt_div_iff₀ (p.in_pos _ hx) (p.in_pos _ hy),mul_comm,mul_comm _ (p.u x)]
    exact (div_lt_div_iff₀ (q.in_pos _ hy) (q.in_pos _ hx)).mp hr

end SingleControl.Inlet
