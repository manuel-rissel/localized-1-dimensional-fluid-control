module
public import SingleControl.UniformReturnSpace
public import Planar.InteriorProof.ShortSteps

/-! Uniform finite programs. The target sheets may depend arbitrarily on
the uncertain inputs. The controls witnessing coverage may depend on the
amplitude only. Squared errors compose with additive exponent and cost. -/

@[expose] public noncomputable section
namespace SingleControl.UniformReturn
open Set

variable {X R : Type} [NormedAddCommGroup X] {T a b s t M E F : ℝ}
  {P : Clock X R T} {B : Set X} {u v w : Sheet X R} {C D : R → ℝ}

def Moves (P : Clock X R T) (B : Set X) (M s t : ℝ) (u v : Sheet X R)
    (E : ℝ) (C : R → ℝ) : Prop :=
  ∀ a, Window T a s → ∀ g : Sheet X R, Covered P a s B M g →
    ∃ f, Covered P a t B M f ∧
      ∀ α : ℝ, |α| ≤ M → ∀ q : R, ∀ x ∈ B,
        dist (f α q x) (v α q x) ^ 2 ≤ Real.exp E *
          (dist (g α q x) (u α q x) ^ 2 + C q)

theorem Moves.refl (P : Clock X R T) (B : Set X) (M s : ℝ) (u : Sheet X R) :
    Moves P B M s s u u 0 0 := by
  intro a _ g hg
  exact ⟨g,hg,fun _ _ _ _ _ => by simp⟩

theorem Moves.trans (h₁ : Moves P B M a b u v E C)
    (h₂ : Moves P B M b t v w F D) (hab : a ≤ b) (hb : b ≤ T)
    (hE : 0 ≤ E) (hD : ∀ q, 0 ≤ D q) :
    Moves P B M a t u w (E+F) (C+D) := by
  intro r hr g hg
  obtain ⟨j,hj,h₁⟩ := h₁ r hr g hg
  obtain ⟨f,hf,h₂⟩ := h₂ r ⟨hr.1,hr.2.1.trans_le hab,hb⟩ j hj
  refine ⟨f,hf,fun α hα q x hx => (h₂ α hα q x hx).trans ?_⟩
  rw [add_comm E, Real.exp_add,mul_assoc,Pi.add_apply,← add_assoc,mul_add (Real.exp E)]
  exact mul_le_mul_of_nonneg_left (add_le_add (h₁ α hα q x hx)
    (le_mul_of_one_le_left (hD q) (Real.one_le_exp_iff.mpr hE))) (Real.exp_pos _).le

theorem Moves.subdivide (P : Clock X R T) (B : Set X) (M : ℝ)
    (p : ℝ → Sheet X R) {e : ℝ → ℝ → ℝ} {c : ℝ → ℝ → R → ℝ}
    (hab : a ≤ b) (hb : b ≤ T)
    (e0 : ∀ s, e s s = 0) (c0 : ∀ s, c s s = 0)
    (eadd : ∀ s ∈ Icc a b, ∀ r ∈ Icc s b, ∀ t ∈ Icc r b, e s t = e s r + e r t)
    (cadd : ∀ s ∈ Icc a b, ∀ r ∈ Icc s b, ∀ t ∈ Icc r b, c s t = c s r + c r t)
    (en : ∀ s ∈ Icc a b, ∀ t ∈ Icc s b, 0 ≤ e s t)
    (cn : ∀ s ∈ Icc a b, ∀ t ∈ Icc s b, ∀ q, 0 ≤ c s t q)
    {δ : ℝ} (hδ : 0 < δ)
    (step : ∀ s ∈ Icc a b, ∀ t ∈ Ioc s b, t-s < δ →
      Moves P B M s t (p s) (p t) (e s t) (c s t)) :
    Moves P B M a b (p a) (p b) (e a b) (c a b) := by
  refine Planar.Interior.Passage.subdivide
    (fun s t => Moves P B M s t (p s) (p t) (e s t) (c s t)) hab ?_ ?_ hδ step
  · intro s _
    rw [e0,c0]
    exact Moves.refl _ _ _ _ _
  intro s hs r hr t ht h₁ h₂
  rw [eadd s hs r hr t ht,cadd s hs r hr t ht]
  exact h₁.trans h₂ hr.1 (hr.2.trans hb) (en s hs r hr)
    (cn r ⟨hs.1.trans hr.1,hr.2⟩ t ht)

variable [NormedSpace ℝ X] {z : X}

theorem Moves.jump (hB : IsCompact B) (hM : 0 < M) (hz : z ∈ space P)
    (s : ℝ) (u : Sheet X R) (A : C(ℝ,ℝ)) :
    Moves P B M s s u (fun α q x => u α q x + A α • z) 0 0 := by
  intro a ha g hg
  exact ⟨_,hg.jump ha hB hM hz A,fun _ _ _ _ _ => by simp⟩

theorem Moves.step (hB : IsCompact B) (hM : 0 < M) (hst : Window T s t)
    (hz : z ∈ space P) (A : C(ℝ,ℝ))
    (he : ∀ α : ℝ, |α| ≤ M → ∀ q : R, ∀ x ∈ B, ∀ y : X,
      dist (P.idle s t q y + A α • z) (v α q x) ^ 2 ≤
        Real.exp E * (dist y (u α q x) ^ 2 + C q)) :
    Moves P B M s t u v E C := by
  intro a ha g hg
  have ht : Window T a t := ⟨ha.1,ha.2.1.trans hst.2.1,hst.2.2⟩
  exact ⟨_,(hg.free ha hst hB hM).jump ht hB hM hz A,
    fun α hα q x hx => he α hα q x hx _⟩

end SingleControl.UniformReturn
