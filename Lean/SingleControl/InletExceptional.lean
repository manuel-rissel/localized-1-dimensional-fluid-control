module
public import SingleControl.InletRatio
import Mathlib.Data.Set.Countable
import Mathlib.Tactic.FieldSimp

/-! # Exceptional parameters for a family of inlets -/
@[expose] public noncomputable section
namespace SingleControl.Inlet
open Set Planar.ArcControl LocalizedBoundary.Spatial
open scoped Topology ContDiff

variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {ι : Type}
  {φ : ℝ → ℝ} {P : ι → Densities c}

/-- Both alternatives allow a different direction for each pair. -/
def RatioFamily (P : ι → Densities c) : Prop :=
  ∀ i j, i ≠ j →
    StrictMonoOn ((P i).u / (P j).u) (Ioo 0 c.L) ∨
    StrictAntiOn ((P i).u / (P j).u) (Ioo 0 c.L)

theorem RatioFamily.at_most_one (h : RatioFamily P) (hφ : Trace c φ) (hn : φ ≠ 0) :
    {i | ¬ InletTest (P i) φ}.Subsingleton := by
  intro i hi j hj
  exact by_contra fun hij => (monotone_ratio hφ hn (h i j hij)).elim hi hj

theorem RatioFamily.injective (h : RatioFamily P) {i j : ι} (hne : i ≠ j) :
    InjOn ((P i).u / (P j).u) (Ioo 0 c.L) :=
  (h i j hne).elim StrictMonoOn.injOn StrictAntiOn.injOn

theorem RatioFamily.even (h : RatioFamily P) :
    {i | ∀ x, (P i).u (c.L-x) = (P i).u x}.Subsingleton := by
  intro i hi j hj
  have hl := c.pos
  let x := c.L / 3
  have hx : x ∈ Ioo 0 c.L := by unfold x; constructor <;> linarith
  have hy : c.L - x ∈ Ioo 0 c.L := by unfold x; constructor <;> linarith
  by_contra hij
  have he := h.injective hij hy hx (by simp only [Pi.div_apply,hi x,hj x])
  unfold x at he
  linarith

theorem RatioFamily.equal_at (h : RatioFamily P) (x y : ℝ) :
    {i | x ∈ Ioo 0 c.L ∧ y ∈ Ioo 0 c.L ∧ x < y ∧ (P i).u x = (P i).u y}.Subsingleton := by
  rintro i ⟨hx,hy,hxy,hi⟩ j ⟨_,_,_,hj⟩
  exact by_contra fun hij => hxy.ne <| h.injective hij hx hy (by simp only [Pi.div_apply,hi,hj])

/-- A single countable set works simultaneously for all smooth traces. -/
theorem RatioFamily.countable (h : RatioFamily P) :
    {i | ∃ φ, Trace c φ ∧ φ ≠ 0 ∧ ¬ InletTest (P i) φ}.Countable := by
  have hc := h.even.countable.union (countable_iUnion fun x : ℚ =>
    countable_iUnion fun y : ℚ => (h.equal_at x y).countable)
  apply hc.mono
  rintro i ⟨φ,hφ,hn,hbad⟩
  by_cases he : ∀ x, (P i).u (c.L-x) = (P i).u x
  · exact Or.inl he
  have hp : ¬Overlap (P i) φ := fun hh => hbad ⟨hh,fun hh' => he hh'.1⟩
  obtain ⟨a,b,hab,hs⟩ := hφ.interval hn
  obtain ⟨x,hxa,hxb⟩ := exists_rat_btwn hab
  obtain ⟨y,hxy,hyb⟩ := exists_rat_btwn hxb
  have hx : (x : ℝ) ∈ Ioo a b := ⟨hxa,hxb⟩
  have hy : (y : ℝ) ∈ Ioo a b := ⟨hxa.trans hxy,hyb⟩
  exact Or.inr (mem_iUnion.mpr ⟨x,mem_iUnion.mpr ⟨y,
    ⟨(hs hx).1,(hs hy).1,hxy,plateau_of_no_overlap hp hs _ hx _ hy⟩⟩⟩)

private theorem ratio_order {R f : ℝ → ℝ} {A B C D : ℝ}
    {p q : Densities c}
    (hf : ∀ x ∈ Ioo 0 c.L, 0 < f x)
    (hp : ∀ x ∈ Ioo 0 c.L, p.u x = (A + B * R x) * f x)
    (hq : ∀ x ∈ Ioo 0 c.L, q.u x = (C + D * R x) * f x)
    {x y : ℝ} (hx : x ∈ Ioo 0 c.L) (hy : y ∈ Ioo 0 c.L)
    (hd : 0 < (B*C-A*D)*(R y-R x)) :
    (p.u / q.u) x < (p.u / q.u) y := by
  rw [Pi.div_apply,Pi.div_apply,div_lt_div_iff₀ (q.in_pos _ hx) (q.in_pos _ hy),
    ← sub_pos,hp x hx,hp y hy,hq x hx,hq y hy]
  convert mul_pos (mul_pos hd (hf x hx)) (hf y hy) using 1
  ring

/-- In particular the normalized inlet of a linear combination has these
coefficients, including for combinations of negative sign. -/
theorem ratio_of_affine {R f : ℝ → ℝ} {A B : ι → ℝ}
    (hf : ∀ x ∈ Ioo 0 c.L, 0 < f x)
    (hm : StrictMonoOn R (Ioo 0 c.L) ∨ StrictAntiOn R (Ioo 0 c.L))
    (hp : ∀ i x, x ∈ Ioo 0 c.L → (P i).u x = (A i + B i * R x) * f x)
    (hd : ∀ i j, i ≠ j → B i * A j - A i * B j ≠ 0) : RatioFamily P := by
  intro i j hne
  have h {x y : ℝ} := ratio_order hf (hp i) (hp j) (x := x) (y := y)
  rcases (hd i j hne).lt_or_gt with hl|hl <;> rcases hm with hm|hm
  · exact Or.inr fun _ hx _ hy hxy =>
      h hy hx (mul_pos_of_neg_of_neg hl (sub_neg.mpr (hm hx hy hxy)))
  · exact Or.inl fun _ hx _ hy hxy =>
      h hx hy (mul_pos_of_neg_of_neg hl (sub_neg.mpr (hm hx hy hxy)))
  · exact Or.inl fun _ hx _ hy hxy => h hx hy (mul_pos hl (sub_pos.mpr (hm hx hy hxy)))
  · exact Or.inr fun _ hx _ hy hxy => h hy hx (mul_pos hl (sub_pos.mpr (hm hx hy hxy)))

theorem ratio_of_combination {R f : ℝ → ℝ} {t m : ι → ℝ}
    (hf : ∀ x ∈ Ioo 0 c.L, 0 < f x)
    (hm : StrictMonoOn R (Ioo 0 c.L) ∨ StrictAntiOn R (Ioo 0 c.L))
    (hp : ∀ i x, x ∈ Ioo 0 c.L → (P i).u x = (t i + R x) * f x / m i)
    (ht : Function.Injective t) (hn : ∀ i, m i ≠ 0) : RatioFamily P := by
  refine ratio_of_affine (A := fun i => t i / m i) (B := fun i => 1 / m i)
    hf hm (fun i x hx => ?_) (fun i j hij => ?_)
  · rw [hp i x hx]
    ring
  · rw [div_mul_div_comm,div_mul_div_comm,← sub_div,one_mul,mul_one]
    exact div_ne_zero (sub_ne_zero.mpr (ht.ne hij.symm)) (mul_ne_zero (hn i) (hn j))

end SingleControl.Inlet
