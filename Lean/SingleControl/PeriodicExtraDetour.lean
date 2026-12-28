module
public import Planar.Fourier

/-! # The explicit Fourier detour

For the two allowed seed frequencies, the pair (1,−1), (1,1) lies on one
circle. The exceptional lines for the intermediate frequency are computed
directly. Every integer parameter from two onwards avoids them.
-/

@[expose] public noncomputable section
namespace SingleControl.PeriodicExtra
open Planar.Fourier

def k : Freq := (1,0)
def l : Freq := (1,1)
def u : Freq := (1,-1)
def v : Freq := (1,1)
def p (n : ℤ) : Freq := grid k l n (n^2)

theorem direct : lenSq u = lenSq v ∧ wedge u v ≠ 0 ∧ multiplier u v = 0 := by
  refine ⟨by decide,by decide,Classical.byContradiction fun h => ?_⟩
  exact ((multiplier_ne_zero u v).mp h).2 (by decide)

/-- Compute both solid diagonals and both dashed lines in the figure. -/
theorem lines (q : Freq) :
    (wedge u q = 0 ↔ q.2 = -q.1) ∧ (wedge v (-q) = 0 ↔ q.2 = q.1) ∧
    (wedge (u+q) (v-q) = 0 ↔ q.2 = 1) ∧ (lenSq (u+q) = lenSq (v-q) ↔ q.1 = 0) := by
  have hw : wedge (u+q) (v-q) = 2 - 2*q.2 := by
    simp [wedge,u,v]
    ring
  have hl : lenSq (u+q) - lenSq (v-q) = 4*q.1 := by
    simp [lenSq,u,v]
    ring
  have huv : wedge u q = q.2 + q.1 := by simp [u,wedge]
  have hv : wedge v (-q) = -q.2 + q.1 := by simp [v,wedge]
  rw [huv,hv,hw]
  omega

theorem first : p 1 = (2,1) ∧ multiplier u (p 1) ≠ 0 ∧ multiplier v (-p 1) ≠ 0 ∧
    wedge (u+p 1) (v-p 1) = 0 ∧ multiplier (u+p 1) (v-p 1) = 0 := by
  rw [multiplier_ne_zero, multiplier_ne_zero v]
  refine ⟨by decide,by decide,by decide,by decide,Classical.byContradiction fun h => ?_⟩
  exact ((multiplier_ne_zero _ _).mp h).1 (by decide)

theorem allowed {n : ℤ} (hn : 2 ≤ n) :
    multiplier u (p n) ≠ 0 ∧ multiplier v (-p n) ≠ 0 ∧ multiplier (u+p n) (v-p n) ≠ 0 := by
  have h₁ : 4 ≤ (p n).2 := by
    simp [p,k,l,grid]; nlinarith
  have h₂ : (p n).2 < (p n).1 := by
    simp [p,k,l,grid]; omega
  have h₃ : 2 < lenSq (p n) := by
    unfold lenSq; nlinarith [sq_nonneg (p n).1]
  obtain ⟨hu,hv,hw,hl⟩ := lines (p n)
  rw [multiplier_ne_zero,multiplier_ne_zero,multiplier_ne_zero]
  have h₄ : lenSq (-(p n)) = lenSq (p n) := by simp [lenSq]
  rw [h₄,show lenSq u = 2 by decide,show lenSq v = 2 by decide]
  exact ⟨⟨mt hu.mp (by omega), h₃.ne⟩,⟨mt hv.mp (by omega), h₃.ne⟩,
    ⟨mt hw.mp (by omega),mt hl.mp (by omega)⟩⟩

theorem initial : Start {k,l} k l :=
  ⟨.seed (by simp),.seed (by simp),by decide,by decide,by decide⟩

/-- Obtain the first summand without using the target (2,0). -/
theorem left : Reach {k,l} u := by
  have a := initial.left
  have b := initial.right
  have c := a.interact b (by decide) (by decide)
  have d := a.interact b.neg (by decide) (by decide)
  have e := d.interact c.neg (by decide) (by decide)
  have f := a.interact c (by decide) (by decide)
  rw [show u = ((k + -l) + -(k+l)) + (k + (k+l)) by decide]
  exact e.interact f (by decide) (by decide)

theorem second :
    p 2 = (6,4) ∧ u+p 2 = (7,3) ∧ v-p 2 = (-5,-3) ∧
    (u+p 2)+(v-p 2) = (2,0) ∧ Reach {k,l} (2,0) := by
  have hp : Reach {k,l} (p 2) := initial.grid_mem (by decide) (by decide)
  obtain ⟨h₁,h₂,h₃⟩ := allowed (n := 2) (by decide)
  have ha := left.of_multiplier hp h₁
  have hb : Reach {k,l} (v-p 2) := by
    rw [sub_eq_add_neg]
    exact initial.right.of_multiplier hp.neg h₂
  have he : (u+p 2)+(v-p 2) = (2,0) := by decide
  refine ⟨by decide,by decide,by decide,he,?_⟩
  rw [← he]
  exact ha.of_multiplier hb h₃

end SingleControl.PeriodicExtra
