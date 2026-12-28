module
public import SingleControl.WavePacketModes
public import SingleControl.WavePacketSelector
public import SingleControl.WavePacketCalculus
import Mathlib.Tactic.Ring

/-! # A real syntax for the frozen Lie polynomials

A leaf has just one compactly supported amplitude and one nonzero
frequency. It sees the weight through the single argument z of evaluation.
There is no branch index in a term.
-/
@[expose] public noncomputable section
namespace SingleControl.WavePacket
open scoped ContDiff

inductive Term (U : Set ℝ) where
  | zero
  | leaf (n : ℤ) (hn : n ≠ 0) (sine : Bool) (a : Slow U)
  | add (P Q : Term U)
  | scale (c : ℝ) (P : Term U)
  | comm (P Q : Term U)

variable {U : Set ℝ}

def Term.eval : Term U → ℝ → ℝ → Ham
  | .zero, _, _ => 0
  | .leaf n _ sine a, z, t => fun x D =>
      (a t * z) * (if sine then (mode n x D).im else (mode n x D).re)
  | .add P Q, z, t => P.eval z t + Q.eval z t
  | .scale c P, z, t => fun x D => c * P.eval z t x D
  | .comm P Q, z, t => bracket (P.eval z t) (Q.eval z t)

def Term.degree : Term U → ℕ
  | .zero => 0
  | .leaf .. => 1
  | .add P Q => max P.degree Q.degree
  | .scale _ P => P.degree
  | .comm P Q => P.degree + Q.degree

theorem Term.smooth (P : Term U) (z t : ℝ) : Smooth (P.eval z t) := by
  induction P with
  | zero => exact contDiff_const
  | leaf n hn sine a =>
    cases sine
    · exact ContDiff.mul contDiff_const (Complex.reCLM.contDiff.comp (wave_smooth n |n|))
    · exact ContDiff.mul contDiff_const (Complex.imCLM.contDiff.comp (wave_smooth n |n|))
  | add _ _ h k => exact h.add k
  | scale c _ h => exact h.scale c
  | comm _ _ h k => exact h.bracket k

abbrev CHam := ℝ → ℝ → ℂ
def rePart (H : CHam) : Ham := fun x D => (H x D).re
def imPart (H : CHam) : Ham := fun x D => (H x D).im

def PartialDiff (H : CHam) : Prop :=
  ∀ x D : ℝ, DifferentiableAt ℝ (fun y => H y D) x ∧ DifferentiableAt ℝ (H x) D

theorem part_deriv {f : ℝ → ℂ} {x : ℝ} (h : DifferentiableAt ℝ f x) (a : ℝ) :
    deriv (fun y => a * (f y).re) x = a * (deriv f x).re ∧
    deriv (fun y => a * (f y).im) x = a * (deriv f x).im := by
  exact ⟨((Complex.reCLM.hasFDerivAt.comp_hasDerivAt x h.hasDerivAt).const_mul a).deriv,
    ((Complex.imCLM.hasFDerivAt.comp_hasDerivAt x h.hasDerivAt).const_mul a).deriv⟩

def mult (a : ℝ) (H : Ham) : Ham := fun x D => a * H x D

/-- Complex bilinearity expressed entirely in terms of four real brackets.
Both coefficients are frozen and can be chosen independently. -/
theorem real_brackets {H G : CHam} (h : PartialDiff H) (k : PartialDiff G) (a b : ℝ) :
    bracket (mult a (rePart H)) (mult b (rePart G)) -
        bracket (mult a (imPart H)) (mult b (imPart G)) =
      mult (a*b) (rePart (cBracket H G)) ∧
    bracket (mult a (rePart H)) (mult b (imPart G)) +
        bracket (mult a (imPart H)) (mult b (rePart G)) =
      mult (a*b) (imPart (cBracket H G)) := by
  constructor <;> funext x D
  all_goals
    obtain ⟨hx,hy⟩ := part_deriv (h x D).1 a
    obtain ⟨hd,he⟩ := part_deriv (h x D).2 a
    obtain ⟨gx,gy⟩ := part_deriv (k x D).1 b
    obtain ⟨gd,ge⟩ := part_deriv (k x D).2 b
    simp only [bracket, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, dx, dd]
    unfold mult rePart imPart
    simp only [hx,hy,hd,he,gx,gy,gd,ge,cBracket,Complex.sub_re,Complex.sub_im,
      Complex.mul_re,Complex.mul_im]
    ring

/-- A real pair evaluates to the two components of a weighted complex function. -/
def Represents (U : Set ℝ) (l : ℕ) (c : ℝ → ℝ → ℝ) (H : CHam) : Prop :=
  ∃ P Q : Term U, P.degree ≤ l ∧ Q.degree ≤ l ∧ ∀ z t,
    P.eval z t = mult (c z t) (rePart H) ∧ Q.eval z t = mult (c z t) (imPart H)

theorem represents_leaf (n : ℤ) (hn : n ≠ 0) (a : Slow U) :
    Represents U 1 (fun z t => a t * z) (mode n) :=
  ⟨.leaf n hn false a,.leaf n hn true a,le_rfl,le_rfl,fun _ _ => ⟨rfl,rfl⟩⟩

theorem Represents.comm {l m : ℕ} {a b : ℝ → ℝ → ℝ} {H G : CHam}
    (h : Represents U l a H) (k : Represents U m b G) (hf : PartialDiff H) (hg : PartialDiff G) :
    Represents U (l+m) (fun z t => a z t * b z t) (cBracket H G) := by
  obtain ⟨P,Q,hp,hq,hpq⟩ := h
  obtain ⟨R,S,hr,hs,hrs⟩ := k
  refine ⟨.add (.comm P R) (.scale (-1) (.comm Q S)),
    .add (.comm P S) (.comm Q R), max_le (Nat.add_le_add hp hr) (Nat.add_le_add hq hs),
    max_le (Nat.add_le_add hp hs) (Nat.add_le_add hq hr),?_⟩
  intro z t
  obtain ⟨e,f⟩ := real_brackets hf hg (a z t) (b z t)
  simp only [Term.eval, (hpq z t).1, (hpq z t).2, (hrs z t).1, (hrs z t).2]
  refine ⟨?_, f⟩
  rw [← e]
  funext x D
  simp [sub_eq_add_neg]

/-- The i-th positive frequency is assigned its own amplitude d i. -/
def gain (a : Slow U) (d : ℕ → Slow U) (l : ℕ) (z t : ℝ) :=
  a t * (∏ i ∈ Finset.range l, d i t) * z^(l+1)

theorem weighted_nest (p : ℕ) (hp : 0 < p) (a : Slow U) (d : ℕ → Slow U)
    (bs : List ℕ) (hb : ∀ b ∈ bs, 0 < b) :
    Represents U (bs.length + 1) (gain a d bs.length) (nest p bs) := by
  induction bs using List.reverseRecOn with
  | nil =>
    rw [List.length_nil, show gain a d 0 = fun z t => a t * z by funext z t; simp [gain]]
    exact represents_leaf (-(p : ℤ)) (by omega) a
  | append_singleton bs b ih =>
    have hb' : ∀ i ∈ bs, 0 < i := fun i hi => hb i (by simp [hi])
    have hb0 := hb b (by simp)
    have h := (ih hb').comm (represents_leaf b (by omega) (d bs.length))
      (nest_diff p bs hb') (fun x D =>
        ⟨(wave_dx _ _ x D).differentiableAt,(wave_dD _ _ x D).differentiableAt⟩)
    rw [show nest p (bs ++ [b]) = cBracket (nest p bs) (mode b) by
      simp [nest,List.foldl_append], List.length_append,List.length_singleton]
    convert h using 1
    funext z t
    rw [gain,gain,Finset.prod_range_succ,pow_succ z (bs.length+1)]
    ring

theorem gain_cutoff (a ρ : Slow U) (h : ∀ t ∈ tsupport a, ρ t = 1)
    (l : ℕ) (z t : ℝ) :
    gain a (fun _ => ρ) l z t = a t * z^(l+1) := by
  by_cases ht : t ∈ tsupport a
  · simp [gain, h t ht]
  · simp [gain, image_eq_zero_of_notMem_tsupport ht]

/-- Normalize the complex constant using a real linear combination. -/
theorem Represents.normalize {l : ℕ} {a : ℝ → ℝ → ℝ} {F : CHam} {u : ℂ}
    (h : Represents U l a (fun x D => u * F x D)) (hu : u ≠ 0) (A B : ℝ) :
    ∃ P : Term U, P.degree ≤ l ∧ ∀ z t x D,
      P.eval z t x D = a z t * (A * (F x D).re + B * (F x D).im) := by
  obtain ⟨P,Q,hp,hq,he⟩ := h
  let v : ℂ := ((A : ℂ) - B * Complex.I) / u
  refine ⟨.add (.scale v.re P) (.scale (-v.im) Q),max_le hp hq,?_⟩
  intro z t x D
  have hv : v * (u * F x D) = ((A : ℂ) - B * Complex.I) * F x D := by
    rw [← mul_assoc, show v * u = _ from div_mul_cancel₀ _ hu]
  have hv' := congrArg Complex.re hv
  rw [Complex.mul_re, Complex.mul_re ((A : ℂ) - B * Complex.I)] at hv'
  conv_rhs at hv' =>
    simp [Complex.mul_re,Complex.mul_im]
  simp only [Term.eval, (he z t).1, (he z t).2, Pi.add_apply, mult, rePart, imPart]
  rw [← hv']
  ring

/-- One degree of the selector, realized on the entire angular lift.
The first slot carries a, and all other slots carry the same plateau. -/
theorem synthesize_power (n : ℤ) (p r : ℕ) (hp : 0 < p) (hs : (r : ℤ) + 1 ≤ p + n)
    (a ρ : Slow U) (h : ∀ t ∈ tsupport a, ρ t = 1) (A B : ℝ) :
    ∃ P : Term U, P.degree ≤ r + 2 ∧ ∀ z t x D,
      P.eval z t x D = a t * z^(r+2) *
        ((A * Real.cos ((n:ℝ)*x) + B * Real.sin ((n:ℝ)*x)) *
          Real.exp (-((2 * (p:ℤ) + n : ℤ) : ℝ) * D)) := by
  obtain ⟨bs,hl,hb,hn,he⟩ := realize_mode p n r hp hs
  have hk := weighted_nest p hp a (fun _ => ρ) bs hb
  rw [he,hl] at hk
  obtain ⟨P,hp',hP⟩ := hk.normalize hn A B
  refine ⟨P,hp',?_⟩
  intro z t x D
  rw [hP,gain_cutoff a ρ h,wave_re,wave_im]
  ring

end SingleControl.WavePacket
