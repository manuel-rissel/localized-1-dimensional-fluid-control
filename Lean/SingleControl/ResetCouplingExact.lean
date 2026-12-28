module
public import SingleControl.ResetCoupling
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Exact free evolution between the reset rearrangements -/
@[expose] public noncomputable section
namespace SingleControl.Injection
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Reset
open scoped Topology InnerProductSpace ContDiff
set_option maxHeartbeats 570000

variable {Ω Γ : Set Plane} {a b d r T s t η θ ε ζ R C M : ℝ}
  {ψ : Plane → ℝ} {x q : Scalar Ω} {F G : ℝ → H Ω}
  {D : Set (Drive Ω T)} {P : Set (Data Ω T)}

variable {n : ℕ} {J : ℕ → Update Ω} {p : Data Ω b}

def Exact (a d : ℝ) (J : ℕ → Update Ω) (p : Data Ω b) : ℕ → Scalar Ω → Prop
  | 0, q => Gap 1 a (⇑p.2) p.1 q
  | k+1, q => ∃ r, Exact a d J p k r ∧
      Gap 1 d (fun t => p.2 (a+(k*d+t))) (J k r) q

theorem Exact.timed (h : Exact a d J p n q) (he : 0 < η) : Timed 1 a d η J p n q := by
  induction n generalizing q with
  | zero => exact h
  | succ k ih =>
    obtain ⟨r,hr,hq⟩ := h
    exact ⟨r,ih hr,J k r,by simpa using he,0,⟨le_rfl,he⟩,
      by simpa only [sub_zero,zero_add] using hq⟩

theorem exact_continuous (dom : Domain Ω Γ) (ha : 0 < a) (hd : 0 < d)
    (ht : a + n*d ≤ b) (J : ℕ → Update Ω) :
    ∃ Z : C(Data Ω b, Scalar Ω), ∀ p, Exact a d J p n (Z p) := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,add_zero] at ht
    obtain ⟨Z,hZ⟩ := initial_continuous dom zero_lt_one ha ht
    exact ⟨Z,hZ⟩
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul] at ht
    obtain ⟨Z,hZ⟩ := ih (by linarith)
    obtain ⟨K,hK⟩ := shifted_continuous dom zero_lt_one hd ha.le (by positivity : 0 ≤ (n:ℝ)*d) ht
    let v := fun p : Data Ω b => (J n (Z p),p.2)
    have hv : Continuous v := ((J n).continuous.comp Z.continuous).prodMk continuous_snd
    exact ⟨⟨fun p => K (v p),K.continuous.comp hv⟩,fun p => ⟨Z p,hZ p,hK (v p)⟩⟩

variable {dom : Domain Ω Γ}

def Preparation.exact (u : Preparation dom a b θ P) (p : Data Ω T) (q : Scalar Ω) : Prop :=
  Exact a ((b-a)/u.count) u.J (initialData u.stop p) u.count q

theorem Preparation.continuous (u : Preparation dom a b θ P) :
    ∃ Z : C(Data Ω T, Scalar Ω), ∀ p, u.exact p (Z p) := by
  have hp := Nat.cast_pos (α := ℝ) |>.mpr u.positive
  have hd := div_pos (sub_pos.mpr u.interval) hp
  have ht : a + (u.count:ℝ)*((b-a)/u.count) ≤ b := by
    rw [mul_div_cancel₀ _ hp.ne',add_sub_cancel]
  obtain ⟨Z,hZ⟩ := exact_continuous dom u.start hd ht u.J
  exact ⟨⟨fun p => Z (initialData u.stop p),Z.continuous.comp
    (initialData_continuous u.stop)⟩,fun p => hZ _⟩

theorem Preparation.exact_ends {u : Preparation dom a b θ P} {z : Data Ω T}
    (h : u.exact z q) : u.ends z q := Exact.timed h u.width.1

end SingleControl.Injection
