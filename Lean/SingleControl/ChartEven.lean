module
public import SingleControl.OddPowers
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Even polynomials on compact subsets of the closed upper half-plane -/
@[expose] public noncomputable section
namespace SingleControl.Chart
open LocalizedBoundary.Spatial Set ContinuousMap

def mon (i j : ℕ) (x : Plane) := x.1 ^ i * x.2 ^ j

inductive EvenPoly : (Plane → ℝ) → Prop
  | basic (a : ℝ) (i j : ℕ) : EvenPoly (fun x => a * mon i (2*j) x)
  | add {p q} : EvenPoly p → EvenPoly q → EvenPoly (p + q)

variable {p q : Plane → ℝ} {D : Set Plane}

theorem EvenPoly.mul (hp : EvenPoly p) (hq : EvenPoly q) : EvenPoly (p * q) := by
  induction hp with
  | basic a i j =>
    induction hq with
    | basic b k l =>
      convert EvenPoly.basic (a*b) (i+k) (j+l) using 1
      funext x
      simp only [Pi.mul_apply,mon,Nat.mul_add,pow_add]
      ring
    | add _ _ h k => rw [mul_add]; exact .add h k
  | add _ _ h k => rw [add_mul]; exact .add h k

theorem EvenPoly.const (a : ℝ) : EvenPoly (fun _ => a) := by
  simpa only [mon, Nat.mul_zero, pow_zero, mul_one] using EvenPoly.basic a 0 0

def algebra (D : Set Plane) : Subalgebra ℝ C(D,ℝ) where
  carrier := {f | ∃ p, EvenPoly p ∧ ∀ x : D, f x = p x}
  mul_mem' := by
    rintro f g ⟨p,hp,he⟩ ⟨q,hq,hf⟩
    exact ⟨p*q,hp.mul hq,fun x => congrArg₂ (· * ·) (he x) (hf x)⟩
  add_mem' := by
    rintro f g ⟨p,hp,he⟩ ⟨q,hq,hf⟩
    exact ⟨p+q,hp.add hq,fun x => congrArg₂ (· + ·) (he x) (hf x)⟩
  algebraMap_mem' a := ⟨_,EvenPoly.const a,fun _ => rfl⟩

theorem separation (hD : ∀ x ∈ D, 0 ≤ x.2) : (algebra D).SeparatesPoints := by
  intro x y h
  by_cases he : x.val.1 = y.val.1
  · let f : C(D,ℝ) := ⟨fun t => t.val.2 ^ 2,continuous_subtype_val.snd.pow 2⟩
    have hf : f ∈ algebra D :=
      ⟨_,EvenPoly.basic 1 0 1,fun t => by simp [f,mon]⟩
    refine ⟨_,⟨f,hf,rfl⟩,fun hn => h (Subtype.ext (Prod.ext he ?_))⟩
    change x.val.2 ^ 2 = y.val.2 ^ 2 at hn
    nlinarith [hD x x.2,hD y y.2]
  · let f : C(D,ℝ) := ⟨fun t => t.val.1,continuous_subtype_val.fst⟩
    have hf : f ∈ algebra D :=
      ⟨_,EvenPoly.basic 1 1 0,fun t => by simp [f,mon]⟩
    exact ⟨_,⟨f,hf,rfl⟩,he⟩

theorem approximate (hc : IsCompact D) (hD : ∀ x ∈ D, 0 ≤ x.2)
    {f : Plane → ℝ} (hf : ContinuousOn f D) {δ : ℝ} (hd : 0 < δ) :
    ∃ p, EvenPoly p ∧ ∀ x ∈ D, |f x - p x| ≤ δ := by
  let : CompactSpace D := isCompact_iff_compactSpace.mp hc
  let F : C(D,ℝ) := ⟨_, continuousOn_iff_continuous_domRestrict.mp hf⟩
  have h := continuousMap_mem_subalgebra_closure_of_separatesPoints (algebra D) (separation hD) F
  obtain ⟨g,⟨p,hp,he⟩,hg⟩ := Metric.mem_closure_iff.mp
    (show F ∈ closure (algebra D : Set C(D,ℝ)) from h) δ hd
  refine ⟨p,hp,fun x hx => ?_⟩
  have ht := (dist_apply_le_dist (f := F) (g := g) ⟨x,hx⟩).trans hg.le
  rwa [he,Real.dist_eq] at ht

end SingleControl.Chart
