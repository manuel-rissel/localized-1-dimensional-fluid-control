module
public import SingleControl.GridPaths
public import SingleControl.Labels
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Half-open squares and their equal subdivisions -/
@[expose] public noncomputable section
namespace SingleControl.Lattice
open MeasureTheory Set Filter Hamilton
open LocalizedBoundary LocalizedBoundary.Spatial

variable {h d : ℝ} {N : ℕ}

def axis (h : ℝ) (i : ℤ) := Ico (h*i) (h*(i+1))

theorem axis_iff (hd : 0 < d) (hdh : d*N = h) (i : ℤ) (x : ℝ) :
    x ∈ axis h i ↔ ∃ k : Fin N, x ∈ axis d (i*N+k) := by
  let y := x/d - i*N
  have hq : x = d*(y + i*N) := by
    dsimp [y]
    rw [sub_add_cancel,mul_div_cancel₀ _ hd.ne']
  have heq : x ∈ axis h i ↔ 0 ≤ y ∧ y < N := by
    rw [axis,mem_Ico,← hdh]
    constructor
    · rintro ⟨hl,hu⟩
      exact ⟨le_of_mul_le_mul_left (by linarith) hd,lt_of_mul_lt_mul_left (by linarith) hd.le⟩
    · rintro ⟨hl,hu⟩
      constructor <;> linarith [mul_nonneg hd.le hl,mul_lt_mul_of_pos_left hu hd]
  have he (k : Fin N) : x ∈ axis d (i*N+k) ↔ k.val ≤ y ∧ y < k.val+1 := by
    rw [axis,mem_Ico]
    push_cast
    constructor
    · rintro ⟨hl,hu⟩
      exact ⟨le_of_mul_le_mul_left (by linarith) hd,lt_of_mul_lt_mul_left (by linarith) hd.le⟩
    · rintro ⟨hl,hu⟩
      constructor <;> linarith [mul_le_mul_of_nonneg_left hl hd.le,mul_lt_mul_of_pos_left hu hd]
  rw [heq]
  constructor
  · rintro ⟨hl,hu⟩
    exact ⟨⟨⌊y⌋₊,(Nat.floor_lt hl).mpr hu⟩,(he _).mpr ⟨Nat.floor_le hl,Nat.lt_floor_add_one y⟩⟩
  · rintro ⟨k,hk⟩
    obtain ⟨hl,hu⟩ := (he k).mp hk
    exact ⟨(Nat.cast_nonneg _).trans hl,hu.trans_le (by exact_mod_cast k.isLt)⟩

theorem cell_iff (hd : 0 < d) (hdh : d*N = h) (i : Index) (x : Plane) :
    x ∈ cell h i ↔ ∃ k : Digit N, x ∈ cell d (offset i k) := by
  change x.1 ∈ axis h i.1 ∧ x.2 ∈ axis h i.2 ↔ _
  rw [axis_iff hd hdh,axis_iff hd hdh]
  exact ⟨fun ⟨⟨k,hk⟩,l,hl⟩ => ⟨(k,l),hk,hl⟩,fun ⟨k,hk,hl⟩ => ⟨⟨k.1,hk⟩,k.2,hl⟩⟩

theorem axis_inj {a b : ℤ} {k l : Fin N}
    (he : a*N+k = b*N+l) : a = b ∧ k = l := by
  have hd {a b : ℤ} {k l : Fin N} (h : a < b) : a*N+(k.val:ℤ) < b*N+l := by
    have h' : a+1 ≤ b := by omega
    have hs := mul_le_mul_of_nonneg_right h' (Int.natCast_nonneg N)
    rw [add_mul,one_mul] at hs
    omega
  rcases lt_trichotomy a b with h|h|h
  · exact (he.not_lt (hd h)).elim
  · exact ⟨h,by subst b; apply Fin.ext; omega⟩
  · exact (he.symm.not_lt (hd h)).elim

variable {I : Type} {z : I → Index}

def fine (z : I → Index) (x : I × Digit N) : Index := offset (z x.1) x.2

theorem fine_inj (hz : Function.Injective z) : Function.Injective (fine (N := N) z) := by
  intro p q hpq
  obtain ⟨h₁,h₂⟩ := axis_inj (show (z p.1).1*N+p.2.1 = (z q.1).1*N+q.2.1 from
    congrArg Prod.fst hpq)
  obtain ⟨h₃,h₄⟩ := axis_inj (show (z p.1).2*N+p.2.2 = (z q.1).2*N+q.2.2 from
    congrArg Prod.snd hpq)
  exact Prod.ext (hz (Prod.ext h₁ h₃)) (Prod.ext h₂ h₄)

def digits (N : ℕ) : Fin (N^2) ≃ Digit N :=
  Fintype.equivOfCardEq (by simp [Digit,sq])

def codes (I : Type) (N : ℕ) : (I × Fin (N^2)) ≃ I × Digit N :=
  Equiv.prodCongr (Equiv.refl I) (digits N)

end SingleControl.Lattice
