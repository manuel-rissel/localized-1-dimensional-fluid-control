module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.Fourier

/-!
# Real phases and the interaction rule

Section 6.5, Corollary 6.4. The smooth vector space carries a real bilinear
interaction. Its Fourier identity (6.3) is stated as an equality of pairs,
with the imaginary unit acting by a quarter turn. The closure argument uses
an independent ambient space, where the interaction need not be defined.
-/

@[expose] public section
noncomputable section
namespace Planar.Modes

open Planar.Fourier

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The signs come from reversing both the frequency and its rotated
amplitude in the cosine and sine velocity fields. -/
structure Phases (V : Type*) [AddCommGroup V] where
  cosine : Freq → V
  sine : Freq → V
  cos_zero : cosine 0 = 0
  sin_zero : sine 0 = 0
  cos_neg : ∀ k, cosine (-k) = -cosine k
  sin_neg : ∀ k, sine (-k) = sine k

abbrev Interaction (V : Type*) [AddCommGroup V] [Module ℝ V] :=
  V →ₗ[ℝ] V →ₗ[ℝ] V

/-- Complex bilinear extension, written on pairs of real fields. -/
def extend (L : Interaction V) (x y : V × V) : V × V :=
  (L x.1 y.1 - L x.2 y.2, L x.1 y.2 + L x.2 y.1)

/-- The projected Fourier identity, with the vanishing opposite-frequency
interaction included. This specifies the action of the bilinear map. -/
def FourierLaw (f : Phases V) (L : Interaction V) : Prop :=
  ∀ k l, extend L (f.cosine k, f.sine k) (f.cosine l, f.sine l) =
    ((-multiplier k l) • f.sine (k + l), multiplier k l • f.cosine (k + l))

/-- The steady-field case of (4.8). For the symmetric interaction
the diagonal is twice the quadratic convection term. -/
def Rule (L : Interaction V) (E : Submodule ℝ V) : Prop :=
  ∀ x y : V, x ∈ E → y ∈ E → L x x = 0 → L x y ∈ E

def Active (f : Phases V) (E : Submodule ℝ V) (k : Freq) : Prop :=
  f.cosine k ∈ E ∧ f.sine k ∈ E

def fields (f : Phases V) (Z : Set Freq) : Set V :=
  {x | ∃ k ∈ Z, x = f.cosine k ∨ x = f.sine k}

def hull (f : Phases V) (Z : Set Freq) : Submodule ℝ V :=
  Submodule.span ℝ (fields f Z)

variable {f : Phases V} {L : Interaction V} {E : Submodule ℝ V}
  {Z : Set Freq} {k l : Freq}

theorem FourierLaw.components (law : FourierLaw f L) (k l : Freq) :
    L (f.cosine k) (f.cosine l) - L (f.sine k) (f.sine l) =
      (-multiplier k l) • f.sine (k + l) ∧
    L (f.cosine k) (f.sine l) + L (f.sine k) (f.cosine l) =
      multiplier k l • f.cosine (k + l) :=
  ⟨congrArg Prod.fst (law k l), congrArg Prod.snd (law k l)⟩

private theorem cancel_pair {a b : V} (he : a = b) (hs : a + b = 0) :
    a = 0 ∧ b = 0 := by
  rw [he] at hs
  have h : (2 : ℝ) • b = 0 := by rw [two_smul]; exact hs
  have hb : b = 0 := (smul_eq_zero.mp h).resolve_left (by norm_num)
  exact ⟨he.trans hb, hb⟩

/-- Both signs of the second frequency are needed to isolate the four
real cross terms from the complex identity. -/
theorem FourierLaw.equal_lengths (law : FourierLaw f L) (he : lenSq k = lenSq l) :
    L (f.cosine k) (f.cosine l) = 0 ∧ L (f.sine k) (f.sine l) = 0 ∧
    L (f.cosine k) (f.sine l) = 0 ∧ L (f.sine k) (f.cosine l) = 0 := by
  have hz (u : Freq) (hu : lenSq k = lenSq u) : multiplier k u = 0 := by
    by_contra hn
    exact ((multiplier_ne_zero k u).mp hn).2 hu
  have he' : lenSq k = lenSq (-l) := by simpa [lenSq] using he
  obtain ⟨hr, hi⟩ := law.components k l
  obtain ⟨hr', hi'⟩ := law.components k (-l)
  rw [hz l he, neg_zero, zero_smul] at hr
  rw [hz l he, zero_smul] at hi
  rw [hz (-l) he', neg_zero, zero_smul, f.cos_neg, f.sin_neg, map_neg] at hr'
  rw [hz (-l) he', zero_smul, f.cos_neg, f.sin_neg, map_neg, ← sub_eq_add_neg] at hi'
  have hrSum : L (f.cosine k) (f.cosine l) + L (f.sine k) (f.sine l) = 0 := by
    rw [← sub_eq_zero.mp hr', add_neg_cancel]
  obtain ⟨hc, hs⟩ := cancel_pair (sub_eq_zero.mp hr) hrSum
  exact ⟨hc, hs, cancel_pair (sub_eq_zero.mp hi') hi⟩

/-- Each real phase gives a legitimate steady first argument in rule (I). -/
theorem FourierLaw.steady (law : FourierLaw f L) (k : Freq) :
    L (f.cosine k) (f.cosine k) = 0 ∧ L (f.sine k) (f.sine k) = 0 := by
  have h := law.equal_lengths (k := k) (l := k) rfl
  exact ⟨h.1, h.2.1⟩

private theorem divide_scalar {a : ℝ} {x : V} (ha : a ≠ 0) (hx : a • x ∈ E) : x ∈ E := by
  simpa only [inv_smul_smul₀ ha] using E.smul_mem a⁻¹ hx

/-- Recover both real phases by four uses of (4.8) and division by the
nonzero Fourier coefficient. -/
theorem active_sum (law : FourierLaw f L) (rule : Rule L E)
    (hk : Active f E k) (hl : Active f E l) (hm : multiplier k l ≠ 0) :
    Active f E (k + l) := by
  obtain ⟨hc, hs⟩ := law.steady k
  obtain ⟨hr, hi⟩ := law.components k l
  unfold Active
  constructor
  · apply divide_scalar hm
    rw [← hi]
    exact E.add_mem (rule _ _ hk.1 hl.2 hc) (rule _ _ hk.2 hl.1 hs)
  · apply divide_scalar (neg_ne_zero.mpr hm)
    rw [← hr]
    exact E.sub_mem (rule _ _ hk.1 hl.1 hc) (rule _ _ hk.2 hl.2 hs)

theorem active_of_reach (law : FourierLaw f L) (rule : Rule L E)
    (seed : ∀ z ∈ Z, Active f E z) (h : Reach Z k) : Active f E k := by
  induction h with
  | zero => exact ⟨by rw [f.cos_zero]; exact E.zero_mem, by rw [f.sin_zero]; exact E.zero_mem⟩
  | seed hz => exact seed _ hz
  | neg _ ih =>
    unfold Active
    rw [f.cos_neg, f.sin_neg]
    exact ⟨E.neg_mem ih.1, ih.2⟩
  | interact _ _ hd he ih₁ ih₂ =>
    exact active_sum law rule ih₁ ih₂ ((multiplier_ne_zero _ _).mpr ⟨hd, he⟩)

/-- The arithmetic hypotheses imply inclusion of every trigonometric
polynomial in any real subspace satisfying the steady interaction rule. -/
theorem all_modes (law : FourierLaw f L) (rule : Rule L E)
    (seed : ∀ z ∈ Z, Active f E z) (hz : ∀ z ∈ Z, z ≠ 0)
    (hgen : AddSubgroup.closure Z = ⊤)
    (hdiff : ∃ k ∈ Z, ∃ l ∈ Z, lenSq k ≠ lenSq l) :
    hull f Set.univ ≤ E := by
  have hall := (lattice_criterion hz).mpr ⟨hgen, hdiff⟩
  unfold hull
  apply Submodule.span_le.mpr
  rintro x ⟨u, _, h⟩
  have hu := active_of_reach law rule seed (hall u)
  rcases h with rfl | rfl
  · exact hu.1
  · exact hu.2

/-- On one circle, the entire span has identically zero bilinear interaction.
The proof uses linearity separately in each argument. -/
theorem circle_vanishes (law : FourierLaw f L) (r : ℤ) (hz : ∀ z ∈ Z, lenSq z = r)
    {x y : V} (hx : x ∈ hull f Z) (hy : y ∈ hull f Z) : L x y = 0 := by
  have aux (a : V) (ha : a ∈ fields f Z) : hull f Z ≤ LinearMap.ker (L a) := by
    unfold hull
    apply Submodule.span_le.mpr
    rintro b ⟨l, hl, hb⟩
    obtain ⟨k, hk, ha'⟩ := ha
    have h := law.equal_lengths ((hz k hk).trans (hz l hl).symm)
    change L a b = 0
    rcases ha' with rfl | rfl <;> rcases hb with rfl | rfl
    · exact h.1
    · exact h.2.2.1
    · exact h.2.2.2
    · exact h.2.1
  have hle : hull f Z ≤ LinearMap.ker (L.flip y) := by
    unfold hull
    apply Submodule.span_le.mpr
    intro a ha
    change L a y = 0
    exact aux a ha hy
  exact hle hx

/-- Closedness and density are used only in the ambient velocity space.
The bilinear map acts on smooth fields before the inclusion. -/
theorem closed_saturation {H : Type*} [AddCommGroup H] [Module ℝ H] [TopologicalSpace H]
    (ι : V →ₗ[ℝ] H) (A : Submodule ℝ H) (hc : IsClosed (A : Set H))
    (hd : Dense ((hull f Set.univ).map ι : Set H))
    (law : FourierLaw f L) (rule : Rule L (A.comap ι))
    (seed : ∀ z ∈ Z, Active f (A.comap ι) z) (hz : ∀ z ∈ Z, z ≠ 0)
    (hgen : AddSubgroup.closure Z = ⊤) (hdiff : ∃ k ∈ Z, ∃ l ∈ Z, lenSq k ≠ lenSq l) :
    A = ⊤ := by
  have hle := all_modes law rule seed hz hgen hdiff
  have hs : ((hull f Set.univ).map ι : Set H) ⊆ (A : Set H) := by
    rintro y ⟨x, hx, rfl⟩
    exact hle hx
  apply top_unique
  intro v _
  have hv : v ∈ closure (A : Set H) := closure_mono hs (hd v)
  rwa [hc.closure_eq] at hv

end Planar.Modes
end
