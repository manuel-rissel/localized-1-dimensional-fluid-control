module
public import SingleControl.Core
public import SingleControl.Edges
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Reflection on neighbouring half-open squares -/
@[expose] public noncomputable section
namespace SingleControl.Lattice
open MeasureTheory Set Filter Hamilton
open LocalizedBoundary LocalizedBoundary.Spatial

variable {h : ℝ} {i j : Index}

def inner (h : ℝ) (i : Index) : Set Plane :=
  Ioo (h*i.1) (h*(i.1+1)) ×ˢ Ioo (h*i.2) (h*(i.2+1))

theorem inner_ae (h : ℝ) (i : Index) : ∀ᵐ x ∂volume, x ∈ cell h i → x ∈ inner h i := by
  rw [Measure.volume_eq_prod]
  have hz (v : ℝ) : ∀ᵐ x : ℝ ∂volume, x ≠ v := by rw [ae_iff]; simp
  have hf : ∀ᵐ x : Plane ∂volume.prod volume, x.1 ≠ h*i.1 :=
    Measure.quasiMeasurePreserving_fst.ae (hz _)
  have hs : ∀ᵐ x : Plane ∂volume.prod volume, x.2 ≠ h*i.2 :=
    Measure.quasiMeasurePreserving_snd.ae (hz _)
  filter_upwards [hf,hs] with x hx hy
  intro hc
  exact ⟨⟨lt_of_le_of_ne hc.1.1 (Ne.symm hx),hc.1.2⟩,⟨lt_of_le_of_ne hc.2.1
    (Ne.symm hy),hc.2.2⟩⟩

structure Pair (h : ℝ) (i j : Index) (B : Box) : Prop where
  cover : B.rect ⊆ cell h i ∪ cell h j
  left : inner h i ⊆ B.rect
  right : inner h j ⊆ B.rect
  fst : B.o.1+B.o.1 = h*i.1+h*j.1+h
  snd : B.o.2+B.o.2 = h*i.2+h*j.2+h

variable {B : Box}

theorem Pair.rev (p : Pair h i j B) : Pair h j i B :=
  ⟨p.cover.trans (union_comm _ _).subset,p.right,p.left,
    by rw [p.fst,add_comm (h*(i.1:ℝ))],by rw [p.snd,add_comm (h*(i.2:ℝ))]⟩

theorem Pair.reflect (p : Pair h i j B) {x : Plane} (hx : x ∈ inner h i) :
    B.o+B.o-x ∈ cell h j := by
  rcases hx with ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩
  simp only [cell,mem_prod,mem_Ico,Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add,p.fst,p.snd]
  constructor <;> constructor <;> linarith

theorem pair_horiz (hp : 0 < h) (a b : ℤ) :
    ∃ B, Pair h (a,b) (a+1,b) B := by
  refine ⟨⟨(h*a+h,h*b+h/2),h,h/2,hp,half_pos hp⟩,?_,?_,?_,?_,?_⟩
  all_goals simp only [subset_def,Box.rect,inner,cell,mem_ofPred_eq,abs_lt,mem_union,mem_prod,
    mem_Ioo,mem_Ico,Int.cast_add,Int.cast_one]
  · rintro x ⟨⟨h₁,h₂⟩,h₃,h₄⟩
    rcases lt_or_ge x.1 (h*(a+1:ℝ)) with hx|hx
    · left; constructor <;> constructor <;> linarith
    · right; constructor <;> constructor <;> linarith
  all_goals first | ring1 | (rintro x ⟨⟨_,_⟩,_,_⟩; constructor <;> constructor <;> linarith)

theorem pair_vert (hp : 0 < h) (a b : ℤ) :
    ∃ B, Pair h (a,b) (a,b+1) B := by
  obtain ⟨B,p⟩ := pair_horiz hp b a
  refine ⟨⟨B.o.swap,B.b,B.a,B.hb,B.ha⟩,?_,?_,?_,p.snd,p.fst⟩
  · intro x hx
    exact (p.cover (show x.swap ∈ B.rect from And.symm hx)).imp And.symm And.symm
  · exact fun x hx => And.symm (p.left (show x.swap ∈ _ from And.symm hx))
  · exact fun x hx => And.symm (p.right (show x.swap ∈ _ from And.symm hx))

theorem pair_of_adj (hp : 0 < h) (ha : Adj i j) : ∃ B, Pair h i j B := by
  obtain ⟨a,b⟩ := i
  obtain ⟨c,d⟩ := j
  simp only [Adj] at ha
  rcases ha with ⟨rfl,h⟩|⟨rfl,h⟩
  · rcases show d = b+1 ∨ b = d+1 by rw [abs_eq (by decide : (0:ℤ) ≤ 1)] at h; omega with hd|hb
    · subst d; exact pair_vert hp _ _
    · subst b
      obtain ⟨B,p⟩ := pair_vert hp a d
      exact ⟨B,p.rev⟩
  · rcases show c = a+1 ∨ a = c+1 by rw [abs_eq (by decide : (0:ℤ) ≤ 1)] at h; omega with hc|ha
    · subst c; exact pair_horiz hp _ _
    · subst a
      obtain ⟨B,p⟩ := pair_horiz hp c b
      exact ⟨B,p.rev⟩

end SingleControl.Lattice
