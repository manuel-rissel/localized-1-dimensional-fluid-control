module
public import SingleControl.ConeEvolution
public import SingleControl.ConePassage

/-! # Finite compositions of wall motions and stationary heat intervals -/

@[expose] public noncomputable section
namespace SingleControl.Cone
open Set MeasureTheory Filter Real SingleControl.Pulse
open scoped Topology ENNReal unitInterval
set_option maxHeartbeats 720000


namespace Transition

def factor (d : ℝ) (l : ℕ → ℝ) (i : ℕ) := -(l i)^2 / d^2

def advance (a l : ℕ → ℝ) (i : ℕ) := a i + (l i)^2

/-- A finite schedule for a family of pulses. The levels are values of
the primitive of b, hence the physical positions are the levels times r.
Every constructor specifies only the geometry, timing and data of a slot.
Its last index computes the resulting limiting profile. -/
inductive History (b : ℕ → ℝ → ℝ) (l : ℕ → ℝ) (d : ℝ) :
    (ℕ → ℝ) → ℝ → (ℝ → ℝ → ℝ) → Prop
  | start :
    History b l d (fun i => 1/2+(l i)^2) (-d)
      (fun r x => if 0 < r then W r d x else 0)
  | wait {a j : ℕ → ℝ} {p t : ℝ} {g : ℝ → ℝ → ℝ}
      (prev : History b l d a p g)
      (ha : ∀ i, 0 ≤ a i) (hj : ∀ i, 0 < j i)
      (he : ∀ i, advance a j i ≤ 1)
      (hp : ∀ i, primitive (b i) (a i) = p)
      (hw : ∀ i, ∀ s ∈ Icc (a i) (advance a j i), b i s = 0)
      (ht : 0 < t) (hu : Tendsto (fun i => (j i)^2) atTop (𝓝 t)) :
    History b l d (advance a j) p (fun r => heatStep (r*p) t (g r))
  | move {a j : ℕ → ℝ} {p q : ℝ} {g : ℝ → ℝ → ℝ}
      (prev : History b l d a p g)
      (ha : ∀ i, 0 ≤ a i) (hj : ∀ i, 0 < j i)
      (he : ∀ i, advance a j i ≤ 1)
      (hp : ∀ i, primitive (b i) (a i) = p)
      (hq : ∀ i, primitive (b i) (advance a j i) = q)
      (hs : ∀ i, ∀ s ∈ Icc (a i) (advance a j i),
        primitive (b i) s ∈ Set.uIcc p q)
      (hw : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ s ∈ Icc (a i) (advance a j i),
        |factor d l i * b i s| ≤ ε)
      (hu : Tendsto j atTop (𝓝 0)) :
    History b l d (advance a j) q (fun r => Change.cut (r*p) (r*q) (g r))

variable {b : ℕ → ℝ → ℝ} {l a : ℕ → ℝ} {d p r B U : ℝ} {g : ℝ → ℝ → ℝ}

theorem slab_bound (c : ∀ i, Cell (b i) r) (hb : ∀ i, Shape (b i))
    (hwall : ∀ i, ∀ s ∈ Icc (0:ℝ) 1, Cell.wallPosition (b i) r s ≤ U)
    (hdata : ∀ i, ∀ s ∈ Icc (0:ℝ) 1, |factor d l i * b i s| ≤ B)
    (ha : ∀ i, a i ∈ Icc (0:ℝ) 1) (hp : ∀ i, primitive (b i) (a i) = p)
    (i : ℕ) (y : ℝ) (hy : 0 ≤ y) :
    |factor d l i * (c i).H (a i) y| ≤ exp (B+U+1-r*p) * exp (-y) := by
  have h := tail (c i) (hb i) (hwall i) (hdata i) (ha i) hy
  rw [Cell.wallPosition,hp] at h
  rwa [← exp_add,show B+U+1-r*p + -y = B+U+1-(r*p+y) by ring]

theorem wall_order {q z : ℝ} (h : z ∈ Set.uIcc p q) (r : ℝ) :
    r*z ≤ max (r*p) (r*q) := by
  rcases le_total 0 r with hr|hr
  · rcases le_total p q with hp|hp
    · exact (mul_le_mul_of_nonneg_left (h.2.trans_eq (max_eq_right hp)) hr).trans
        (le_max_right _ _)
    · exact (mul_le_mul_of_nonneg_left (h.2.trans_eq (max_eq_left hp)) hr).trans
        (le_max_left _ _)
  · rcases le_total p q with hp|hp
    · have h' : p ≤ z := (min_eq_left hp).symm.trans_le h.1
      exact (mul_le_mul_of_nonpos_left h' hr).trans (le_max_left _ _)
    · have h' : q ≤ z := (min_eq_right hp).symm.trans_le h.1
      exact (mul_le_mul_of_nonpos_left h' hr).trans (le_max_right _ _)


/-- Induction over a finite wall history computes the limiting pulse at
each stage, including consecutive changes without any free delay. -/
theorem History.limit (h : History b l d a p g) (hd : 0 < d)
    (hf : ∀ i, First (b i) (1/2) d (l i)) (hl : Tendsto l atTop (𝓝 0))
    (c : ∀ i, Cell (b i) r)
    (hwall : ∀ i, ∀ s ∈ Icc (0:ℝ) 1, Cell.wallPosition (b i) r s ≤ U)
    (hdata : ∀ i, ∀ s ∈ Icc (0:ℝ) 1, |factor d l i * b i s| ≤ B) :
    LocalAE (fun i => physical (r*p) (fun y => factor d l i * (c i).H (a i) y)) (g r) := by
  have hb (i) := (hf i).admissible
  induction h with
  | start =>
    have hw (i : ℕ) : Cell.wallPosition (b i) r (1/2 + l i ^ 2) = r * (-d) := by
      simpa only [mul_one,P_one,mul_neg] using (hf i).location r (t := 1) (by norm_num)
    have he (i : ℕ) : ((hf i).change (c i)).final =
        physical (r * (-d)) (fun y => factor d l i * (c i).H (1/2 + l i ^ 2) y) :=
      Change.final_eq _ _ _ _ _ (hw i)
    simp_rw [← he]
    exact Change.first_ae hf c hd hl
  | @wait a j p t g _ ha hj he hp hw ht hu ih =>
    have h₀ (i : ℕ) : a i ∈ Icc (0:ℝ) 1 :=
      ⟨ha i,(le_add_of_nonneg_right (sq_nonneg (j i))).trans (he i)⟩
    exact stationary_ae c hb ha hj he hw (slab_bound c hb hwall hdata h₀ hp) ih ht hu
  | @move a j p q g _ ha hj he hp hq hs hw hu ih =>
    have h₀ (i : ℕ) : a i ∈ Icc (0:ℝ) 1 :=
      ⟨ha i,(le_add_of_nonneg_right (sq_nonneg (j i))).trans (he i)⟩
    refine moving_ae c hb ha hj he (fun i => congrArg (r * ·) (hp i))
      (fun i => congrArg (r * ·) (hq i)) (fun i s h => wall_order (hs i s h) r) hw
      (exp_pos (B+U+1-r*p)) ?_ ih hu
    intro i y hy
    exact (slab_bound c hb hwall hdata h₀ hp i y hy).trans
      (mul_le_of_le_one_right (exp_pos _).le (exp_le_one_iff.mpr (neg_nonpos.mpr hy)))


/-- First moment after the last return, with all short-time limits now
taken. The sign here corresponds to the physical cell H. -/
theorem History.terminal (h : History b l d (fun _ => 1) 0 g) (hd : 0 < d)
    (hf : ∀ i, First (b i) (1/2) d (l i)) (hl : Tendsto l atTop (𝓝 0))
    (c : ∀ i, Cell (b i) r)
    (hwall : ∀ i, ∀ s ∈ Icc (0:ℝ) 1, Cell.wallPosition (b i) r s ≤ U)
    (hdata : ∀ i, ∀ s ∈ Icc (0:ℝ) 1, |factor d l i * b i s| ≤ B) :
    ∀ᵐ z ∂volume.restrict (Ioi (0:ℝ)),
      Tendsto (fun i => (l i)^2/d^2/mass * (c i).H 1 z) atTop
        (𝓝 (-(g r z)/mass)) := by
  have hi := h.limit hd hf hl c hwall hdata
  rw [mul_zero] at hi
  filter_upwards [hi.halfline] with z hz
  simp only [zero_add] at hz
  apply ((hz.neg).div_const mass).congr'
  refine Eventually.of_forall fun i => ?_
  unfold factor
  ring

/-- A construction problem only in terms of time slots and explicit
heat integrals. It contains no assumption of convergence of PDE solutions. -/
def Schedules (τ : Measure I) (R : ℝ) : Prop :=
  ∀ n k : ℕ, k ≤ n → ∀ᶠ ρ in 𝓝[>] (0:ℝ), ∀ᶠ D : ℝ in atTop,
    ∃ (b : ℕ → ℝ → ℝ) (l : ℕ → ℝ) (B U : ℝ) (g : ℝ → ℝ → ℝ),
      (∀ i, First (b i) (1/2) (1/D) (l i)) ∧ Tendsto l atTop (𝓝 0) ∧
      (∀ i, ∀ r : ℝ, |r| ≤ R → ∀ s ∈ Icc (0:ℝ) 1, Cell.wallPosition (b i) r s ≤ U) ∧
      (∀ i, ∀ s ∈ Icc (0:ℝ) 1, |factor (1/D) l i * b i s| ≤ B) ∧
      History b l (1/D) (fun _ => 1) 0 g ∧
      ∀ r : ℝ, |r| ≤ R →
        (∫ z in Ioi (0:ℝ), z * g r z) = max r 0 * mass * strip τ D ρ r (cuts n k)

theorem Schedules.short {τ : Measure I} {R : ℝ} (h : Schedules τ R) :
    ShortPulses τ R := by
  intro n k hk
  filter_upwards [h n k hk] with ρ hρ
  filter_upwards [hρ,eventually_gt_atTop 0] with D hD hD'
  obtain ⟨b,l,B,U,g,hf,hl,hw,hb,hg,he⟩ := hD
  refine ⟨b,l,B/mass,U,hf,hl,hw,?_,?_⟩
  · intro i s hs
    have h' := div_le_div_of_nonneg_right (hb i s hs) mass_pos.le
    rw [factor,neg_div,neg_mul,abs_neg] at h'
    rwa [div_mul_eq_mul_div,abs_div,abs_of_pos mass_pos]
  · intro r hr
    refine ⟨fun z => -(g r z)/mass,
      hg.terminal (by positivity) hf hl (fun i => (hf i).admissible.cells r)
        (fun i => hw i r hr) hb,?_⟩
    simp only [← mul_div_assoc,mul_neg,integral_div,integral_neg,he r hr]
    have hp := mass_pos
    field_simp


end Transition
end SingleControl.Cone
