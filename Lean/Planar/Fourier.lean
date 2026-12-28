module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Mathlib.Tactic

/-!
# Fourier interactions on the two-dimensional torus

The arithmetic of Section 6.5, Corollary 6.4. A frequency represents both
real phases. We adjoin zero for the group argument. The proof passes from
one genuine interaction to a positive grid and then uses a parabola inside
the grid to avoid the exceptional lines.

The analytic passage from frequencies to a closed control space and the
invariance of the evolution under Fourier support constraints are separate.
-/

@[expose] public section
noncomputable section
namespace Planar.Fourier

open Filter

abbrev Freq := ℤ × ℤ

def wedge (k l : Freq) : ℤ := k.1 * l.2 - k.2 * l.1

def ip (k l : Freq) : ℤ := k.1 * l.1 + k.2 * l.2

def lenSq (k : Freq) : ℤ := k.1 ^ 2 + k.2 ^ 2

def turn (k : Freq) : Freq := (-k.2, k.1)

private theorem len_pos {k : Freq} (hk : k ≠ 0) : 0 < lenSq k := by
  unfold lenSq
  by_cases hx : k.1 = 0
  · have hy : k.2 ≠ 0 := fun hy => hk (Prod.ext hx hy)
    rw [hx]
    nlinarith [sq_pos_of_ne_zero hy]
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx) (sq_nonneg _)

private theorem nonzero_pair {k l : Freq} (hd : wedge k l ≠ 0) : k ≠ 0 ∧ l ≠ 0 := by
  constructor
  · intro hk
    exact hd (by simp [hk, wedge])
  · intro hl
    exact hd (by simp [hl, wedge])

theorem phase_steady (k : Freq) : ip (turn k) k = 0 := by
  simp only [ip, turn]
  ring

/-- Numerator of the orthogonal projection along the rotated sum. -/
theorem projected_difference (k l : Freq) :
    ip (turn (l - k)) (turn (k + l)) = lenSq l - lenSq k := by
  simp only [ip, turn, lenSq, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add]
  ring

/-- Real coefficient in (6.3) after extracting the imaginary unit. -/
def multiplier (k l : Freq) : ℝ :=
  (wedge k l : ℝ) * (ip (turn (l - k)) (turn (k + l)) : ℝ) / (lenSq (k + l) : ℝ)

/-- The degeneracy at zero causes no extra case since opposite modes are parallel. -/
theorem multiplier_ne_zero (k l : Freq) :
    multiplier k l ≠ 0 ↔ wedge k l ≠ 0 ∧ lenSq k ≠ lenSq l := by
  unfold multiplier
  rw [projected_difference]
  constructor
  · intro h
    constructor
    · intro he
      exact h (by simp [he])
    · intro he
      exact h (by simp [he])
  · rintro ⟨hw, he⟩
    have hs : k + l ≠ 0 := by
      intro h
      have hl : l = -k := by
        calc
          l = -k + (k + l) := by abel
          _ = -k := by rw [h, add_zero]
      apply hw
      rw [hl]
      simp only [wedge, Prod.fst_neg, Prod.snd_neg]
      ring
    have hn : lenSq l - lenSq k ≠ 0 := sub_ne_zero.mpr (Ne.symm he)
    have hp := (len_pos hs).ne'
    exact div_ne_zero (mul_ne_zero (by exact_mod_cast hw) (by exact_mod_cast hn))
      (by exact_mod_cast hp)

/-- Finite derivations by the allowed additions, including the adjoined origin. -/
inductive Reach (Z : Set Freq) : Freq → Prop
  | zero : Reach Z 0
  | seed {k : Freq} : k ∈ Z → Reach Z k
  | neg {k : Freq} : Reach Z k → Reach Z (-k)
  | interact {k l : Freq} : Reach Z k → Reach Z l → wedge k l ≠ 0 →
      lenSq k ≠ lenSq l → Reach Z (k + l)

variable {Z : Set Freq} {k l u v : Freq}

theorem Reach.of_multiplier (hk : Reach Z k) (hl : Reach Z l)
    (hm : multiplier k l ≠ 0) : Reach Z (k + l) := by
  obtain ⟨hd, he⟩ := (multiplier_ne_zero k l).mp hm
  exact hk.interact hl hd he

/-! ## The two obstructions -/

theorem Reach.mem_closure (hu : Reach Z u) : u ∈ AddSubgroup.closure Z := by
  induction hu with
  | zero => exact (AddSubgroup.closure Z).zero_mem
  | seed hk => exact AddSubgroup.subset_closure hk
  | neg _ ih => exact (AddSubgroup.closure Z).neg_mem ih
  | interact _ _ _ _ ih₁ ih₂ => exact (AddSubgroup.closure Z).add_mem ih₁ ih₂

/-- On a circle every candidate for a nondegenerate addition has equal lengths. -/
theorem Reach.circle (hu : Reach Z u) (r : ℤ) (hZ : ∀ z ∈ Z, lenSq z = r) :
    u ≠ 0 → lenSq u = r := by
  induction hu with
  | zero => intro h; exact (h rfl).elim
  | seed hk => intro _; exact hZ _ hk
  | neg _ ih =>
    intro hn
    rw [← ih (fun h => hn (by rw [h, neg_zero]))]
    simp [lenSq]
  | interact _ _ hd he ih₁ ih₂ =>
    obtain ⟨h₁, h₂⟩ := nonzero_pair hd
    exact (he ((ih₁ h₁).trans (ih₂ h₂).symm)).elim

/-- No finiteness assumption is needed for the lattice obstructions. -/
theorem necessary (hall : ∀ u, Reach Z u) :
    AddSubgroup.closure Z = ⊤ ∧ ∃ k ∈ Z, ∃ l ∈ Z, lenSq k ≠ lenSq l := by
  constructor
  · apply top_unique
    intro u _
    exact (hall u).mem_closure
  · by_contra hn
    have hcircle : ∃ r, ∀ z ∈ Z, lenSq z = r := by
      by_cases hZ : Z.Nonempty
      · obtain ⟨k, hk⟩ := hZ
        refine ⟨lenSq k, fun z hz => ?_⟩
        by_contra he
        exact hn ⟨z, hz, k, hk, he⟩
      · exact ⟨0, fun z hz => (hZ ⟨z, hz⟩).elim⟩
    obtain ⟨r, hr⟩ := hcircle
    have h₁ := (hall (1, 0)).circle r hr (by decide)
    have h₂ := (hall (1, 1)).circle r hr (by decide)
    norm_num [lenSq] at h₁ h₂
    omega

/-! ## Selecting the initial interaction -/

private theorem transverse {x : Freq} (hd : wedge k l ≠ 0) (hx : x ≠ 0) :
    wedge x k ≠ 0 ∨ wedge x l ≠ 0 := by
  by_contra! hh
  obtain ⟨h₁, h₂⟩ := hh
  apply hx
  have hx₁ : x.1 * wedge k l = 0 := by
    unfold wedge at h₁ h₂ ⊢
    linear_combination k.1 * h₂ - l.1 * h₁
  have hx₂ : x.2 * wedge k l = 0 := by
    unfold wedge at h₁ h₂ ⊢
    linear_combination k.2 * h₂ - l.2 * h₁
  exact Prod.ext ((mul_eq_zero.mp hx₁).resolve_right hd)
    ((mul_eq_zero.mp hx₂).resolve_right hd)

private def parallelGroup (k : Freq) : AddSubgroup Freq where
  carrier := {u | wedge k u = 0}
  zero_mem' := by change wedge k 0 = 0; simp [wedge]
  add_mem' := by
    intro u v hu hv
    change wedge k u = 0 at hu
    change wedge k v = 0 at hv
    change wedge k (u + v) = 0
    simp only [wedge, Prod.fst_add, Prod.snd_add] at hu hv ⊢
    linear_combination hu + hv
  neg_mem' := by
    intro u hu
    change wedge k u = 0 at hu
    change wedge k (-u) = 0
    simp only [wedge, Prod.fst_neg, Prod.snd_neg] at hu ⊢
    linear_combination -hu

private theorem outside_line (hgen : AddSubgroup.closure Z = ⊤) (hk : k ≠ 0) :
    ∃ w ∈ Z, wedge k w ≠ 0 := by
  by_contra! hn
  have hle : AddSubgroup.closure Z ≤ parallelGroup k :=
    (AddSubgroup.closure_le (parallelGroup k)).mpr (by intro w hw; exact hn w hw)
  rw [hgen] at hle
  have h₁ : wedge k (1, 0) = 0 := hle (show (1, 0) ∈ (⊤ : AddSubgroup Freq) by trivial)
  have h₂ : wedge k (0, 1) = 0 := hle (show (0, 1) ∈ (⊤ : AddSubgroup Freq) by trivial)
  simp [wedge] at h₁ h₂
  exact hk (Prod.ext h₂ h₁)

private theorem initial_pair (hz : ∀ z ∈ Z, z ≠ 0) (hgen : AddSubgroup.closure Z = ⊤)
    (hdiff : ∃ k ∈ Z, ∃ l ∈ Z, lenSq k ≠ lenSq l) :
    ∃ k ∈ Z, ∃ l ∈ Z, wedge k l ≠ 0 ∧ lenSq k ≠ lenSq l := by
  obtain ⟨a, ha, b, hb, he⟩ := hdiff
  by_cases hd : wedge a b = 0
  · obtain ⟨w, hw, haw⟩ := outside_line hgen (hz a ha)
    have hba : wedge b a = 0 := by unfold wedge at hd ⊢; linear_combination -hd
    have hbw := (transverse haw (hz b hb)).resolve_left (not_not.mpr hba)
    by_cases h : lenSq a = lenSq w
    · exact ⟨b, hb, w, hw, hbw, fun e => he (h.trans e.symm)⟩
    · exact ⟨a, ha, w, hw, haw, h⟩
  · exact ⟨a, ha, b, hb, hd, he⟩

/-- After changing one sign the chosen pair makes a nonobtuse angle. -/
structure Start (Z : Set Freq) (k l : Freq) : Prop where
  left : Reach Z k
  right : Reach Z l
  independent : wedge k l ≠ 0
  unequal : lenSq k ≠ lenSq l
  angle : 0 ≤ ip k l

theorem choose_start (hz : ∀ z ∈ Z, z ≠ 0) (hgen : AddSubgroup.closure Z = ⊤)
    (hdiff : ∃ k ∈ Z, ∃ l ∈ Z, lenSq k ≠ lenSq l) :
    ∃ k l, Start Z k l := by
  obtain ⟨a, ha, b, hb, hd, he⟩ := initial_pair hz hgen hdiff
  by_cases h : 0 ≤ ip a b
  · exact ⟨a, b, .seed ha, .seed hb, hd, he, h⟩
  · refine ⟨a, -b, .seed ha, .neg (.seed hb), ?_, ?_, ?_⟩
    · rw [show wedge a (-b) = -wedge a b by simp [wedge]; ring]
      exact neg_ne_zero.mpr hd
    · simpa [lenSq] using he
    · rw [show ip a (-b) = -ip a b by simp [ip]; ring]
      exact neg_nonneg.mpr (le_of_not_ge h)

/-! ## The positive grid -/

def grid (k l : Freq) (n m : ℤ) : Freq :=
  (n * k.1 + m * l.1, n * k.2 + m * l.2)

private theorem grid_step_left (k l : Freq) (n m : ℤ) :
    grid k l (n + 1) m = grid k l n m + k := by
  apply Prod.ext <;> simp only [grid, Prod.fst_add, Prod.snd_add] <;> ring

private theorem grid_step_right (k l : Freq) (n m : ℤ) :
    grid k l n (m + 1) = grid k l n m + l := by
  apply Prod.ext <;> simp only [grid, Prod.fst_add, Prod.snd_add] <;> ring

theorem Start.growth (s : Start Z k l) {n m : ℤ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    lenSq k < lenSq (grid k l n m) ∧ lenSq l < lenSq (grid k l n m) ∧
      n < lenSq (grid k l n m) := by
  obtain ⟨hk, hl⟩ := nonzero_pair s.independent
  have ha : 1 ≤ lenSq k := by have := len_pos hk; omega
  have hb : 1 ≤ lenSq l := by have := len_pos hl; omega
  have h₁ : n ≤ n ^ 2 := by nlinarith
  have h₂ : m ≤ m ^ 2 := by nlinarith
  have h₃ := mul_le_mul_of_nonneg_right (hn.trans h₁) (show 0 ≤ lenSq k by omega)
  have h₄ := mul_le_mul_of_nonneg_right (hm.trans h₂) (show 0 ≤ lenSq l by omega)
  have h₅ := mul_le_mul_of_nonneg_left ha (sq_nonneg n)
  have hn₀ : 0 ≤ n := by omega
  have hm₀ : 0 ≤ m := by omega
  have h₆ := mul_nonneg (show 0 ≤ 2 * n * m by positivity) s.angle
  have he : lenSq (grid k l n m) =
      n ^ 2 * lenSq k + m ^ 2 * lenSq l + 2 * n * m * ip k l := by
    simp only [lenSq, grid, ip]
    ring
  rw [he]
  simp only [one_mul, mul_one] at h₃ h₄ h₅
  omega

private theorem Start.grid_nat (s : Start Z k l) (n m : ℕ) :
    Reach Z (grid k l ((n : ℤ) + 1) ((m : ℤ) + 1)) := by
  induction n with
  | zero =>
    induction m with
    | zero =>
      have h : grid k l (((0 : ℕ) : ℤ) + 1) (((0 : ℕ) : ℤ) + 1) = k + l := by
        apply Prod.ext <;> simp [grid]
      rw [h]
      exact s.left.interact s.right s.independent s.unequal
    | succ m ih =>
      rw [Nat.cast_succ, grid_step_right]
      apply ih.interact s.right
      · rw [show wedge (grid k l (((0 : ℕ) : ℤ) + 1) ((m : ℤ) + 1)) l = wedge k l by
          simp [grid, wedge]; ring]
        exact s.independent
      · exact ne_of_gt (s.growth (by omega) (by omega)).2.1
  | succ n ih =>
    rw [Nat.cast_succ, grid_step_left]
    apply ih.interact s.left
    · rw [show wedge (grid k l ((n : ℤ) + 1) ((m : ℤ) + 1)) k =
          -(((m : ℤ) + 1) * wedge k l) by simp only [grid, wedge]; ring]
      exact neg_ne_zero.mpr (mul_ne_zero (by omega) s.independent)
    · exact ne_of_gt (s.growth (by omega) (by omega)).1

theorem Start.grid_mem (s : Start Z k l) {n m : ℤ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    Reach Z (grid k l n m) := by
  have h := s.grid_nat (n - 1).toNat (m - 1).toNat
  rw [Int.toNat_of_nonneg (show 0 ≤ n - 1 by omega),
    Int.toNat_of_nonneg (show 0 ≤ m - 1 by omega), sub_add_cancel, sub_add_cancel] at h
  exact h

/-! ## Avoiding all four exceptional lines at once -/

private theorem large_multiple {n a t : ℤ} (h₁ : t < n) (h₂ : -t < n) (ha : a ≠ 0) :
    n * a ≠ t := by
  have hn : 0 ≤ n := by omega
  intro heq
  rcases lt_or_gt_of_ne ha with h | h
  · have := mul_le_mul_of_nonneg_left (show a ≤ -1 by omega) hn
    nlinarith
  · have := mul_le_mul_of_nonneg_left (show 1 ≤ a by omega) hn
    nlinarith

/-- A nonconstant integer quadratic of this form eventually misses any fixed
value. First exclude a zero of the linear factor, then use divisibility by n. -/
theorem avoid_value (a b t : ℤ) (h : a ≠ 0 ∨ b ≠ 0) :
    ∀ᶠ n : ℤ in atTop, n * a + n ^ 2 * b ≠ t := by
  filter_upwards [eventually_gt_atTop t, eventually_gt_atTop (-t),
    eventually_gt_atTop a, eventually_gt_atTop (-a)] with n ht ht' ha ha'
  have hlin : a + n * b ≠ 0 := by
    by_cases hb : b = 0
    · rw [hb, mul_zero, add_zero]
      exact h.resolve_right (not_not.mpr hb)
    · have hne : n * b ≠ -a := large_multiple ha' (by omega) hb
      omega
  rw [show n * a + n ^ 2 * b = n * (a + n * b) by ring]
  exact large_multiple ht ht' hlin

theorem avoid_line (hd : wedge k l ≠ 0) (hu : u ≠ 0) (t : ℤ) :
    ∀ᶠ n : ℤ in atTop, wedge u (grid k l n (n ^ 2)) ≠ t := by
  filter_upwards [avoid_value _ _ t (transverse hd hu)] with n hn
  rw [show wedge u (grid k l n (n ^ 2)) = n * wedge u k + n ^ 2 * wedge u l by
    simp only [grid, wedge]; ring]
  exact hn

/-- Coefficients of the line on which the last two squared lengths agree. -/
private def doubleTurn (u : Freq) : Freq := (-2 * u.2, 2 * u.1)

private theorem doubleTurn_ne (hu : u ≠ 0) : doubleTurn u ≠ 0 := by
  intro h
  have h₁ : -2 * u.2 = 0 := congrArg Prod.fst h
  have h₂ : 2 * u.1 = 0 := congrArg Prod.snd h
  exact hu (Prod.ext (show u.1 = 0 by omega) (show u.2 = 0 by omega))

/-- Three permitted interactions replace one possibly forbidden addition. -/
theorem Start.add (s : Start Z k l) (hu : Reach Z u) (hv : Reach Z v) :
    Reach Z (u + v) := by
  by_cases hu₀ : u = 0
  · rwa [hu₀, zero_add]
  by_cases hv₀ : v = 0
  · rwa [hv₀, add_zero]
  by_cases hw₀ : u + v = 0
  · rw [hw₀]
    exact .zero
  have hall : ∀ᶠ n : ℤ in atTop,
      1 ≤ n ∧ lenSq u < n ∧ lenSq v < n ∧
      wedge u (grid k l n (n ^ 2)) ≠ 0 ∧
      wedge v (grid k l n (n ^ 2)) ≠ 0 ∧
      wedge (u + v) (grid k l n (n ^ 2)) ≠ wedge u v ∧
      wedge (doubleTurn (u + v)) (grid k l n (n ^ 2)) ≠ lenSq u - lenSq v := by
    filter_upwards [eventually_ge_atTop (1 : ℤ), eventually_gt_atTop (lenSq u),
      eventually_gt_atTop (lenSq v), avoid_line s.independent hu₀ 0,
      avoid_line s.independent hv₀ 0, avoid_line s.independent hw₀ (wedge u v),
      avoid_line s.independent (doubleTurn_ne hw₀) (lenSq u - lenSq v)]
      with n h₁ h₂ h₃ h₄ h₅ h₆ h₇
    exact ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩
  obtain ⟨n, hn, hnu, hnv, hdu, hdv, hdw, hel⟩ := hall.exists
  let p := grid k l n (n ^ 2)
  have hn₂ : 1 ≤ n ^ 2 := by nlinarith
  have hp : Reach Z p := s.grid_mem hn hn₂
  have hbig : n < lenSq p := (s.growth hn hn₂).2.2
  have hl : Reach Z (u + p) := hu.interact hp hdu (ne_of_lt (hnu.trans hbig))
  have hr : Reach Z (v + -p) := by
    apply hv.interact hp.neg
    · rw [show wedge v (-p) = -wedge v p by simp [wedge]; ring]
      exact neg_ne_zero.mpr hdv
    · rw [show lenSq (-p) = lenSq p by simp [lenSq]]
      exact ne_of_lt (hnv.trans hbig)
  have hdet : wedge (u + p) (v + -p) ≠ 0 := by
    intro h
    apply hdw
    change wedge (u + v) p = wedge u v
    simp only [wedge, Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg] at h ⊢
    linear_combination -h
  have hlen : lenSq (u + p) ≠ lenSq (v + -p) := by
    intro h
    apply hel
    change wedge (doubleTurn (u + v)) p = lenSq u - lenSq v
    simp only [wedge, lenSq, doubleTurn, Prod.fst_add, Prod.snd_add,
      Prod.fst_neg, Prod.snd_neg] at h ⊢
    linear_combination -h
  rw [show u + v = (u + p) + (v + -p) by abel]
  exact hl.interact hr hdet hlen

/-- With one interacting pair the entire orbit, including zero, is the
integer span of the seeds. This also describes proper sublattices. -/
theorem Start.reach_iff_mem (s : Start Z k l) (u : Freq) :
    Reach Z u ↔ u ∈ AddSubgroup.closure Z := by
  let G : AddSubgroup Freq :=
    { carrier := {x | Reach Z x}
      zero_mem' := Reach.zero
      add_mem' := by intro a b ha hb; exact s.add ha hb
      neg_mem' := by intro a ha; exact Reach.neg ha }
  have hle : AddSubgroup.closure Z ≤ G :=
    (AddSubgroup.closure_le G).mpr (by intro a ha; exact Reach.seed ha)
  exact ⟨fun h => h.mem_closure, fun h => hle h⟩

/-- Sharp criterion of Corollary 6.4 at the level of frequency generation.
The sign rule allows a seed family to be specified by one representative
from each pair. -/
theorem lattice_criterion (hz : ∀ z ∈ Z, z ≠ 0) :
    (∀ u, Reach Z u) ↔
      AddSubgroup.closure Z = ⊤ ∧ ∃ k ∈ Z, ∃ l ∈ Z, lenSq k ≠ lenSq l := by
  refine ⟨necessary, ?_⟩
  rintro ⟨hgen, hdiff⟩
  obtain ⟨a, b, s⟩ := choose_start hz hgen hdiff
  intro u
  rw [s.reach_iff_mem, hgen]
  trivial

/-! ## Two representatives and the examples of Figure 24 -/

private def pairGroup (k l : Freq) : AddSubgroup Freq where
  carrier := {u | ∃ a b : ℤ, grid k l a b = u}
  zero_mem' := by
    refine ⟨0, 0, ?_⟩
    apply Prod.ext <;> simp [grid]
  add_mem' := by
    rintro u v ⟨a, b, rfl⟩ ⟨c, d, rfl⟩
    refine ⟨a + c, b + d, ?_⟩
    apply Prod.ext <;> simp only [grid, Prod.fst_add, Prod.snd_add] <;> ring
  neg_mem' := by
    rintro u ⟨a, b, rfl⟩
    refine ⟨-a, -b, ?_⟩
    apply Prod.ext <;> simp only [grid, Prod.fst_neg, Prod.snd_neg] <;> ring

theorem span_pair (k l u : Freq) :
    u ∈ AddSubgroup.closure ({k, l} : Set Freq) ↔ ∃ a b : ℤ, grid k l a b = u := by
  constructor
  · have hle : AddSubgroup.closure ({k, l} : Set Freq) ≤ pairGroup k l := by
      apply (AddSubgroup.closure_le (pairGroup k l)).mpr
      intro x hx
      rcases Set.mem_insert_iff.mp hx with rfl | h
      · refine ⟨1, 0, ?_⟩
        apply Prod.ext <;> simp [grid]
      · rw [Set.mem_singleton_iff.mp h]
        refine ⟨0, 1, ?_⟩
        apply Prod.ext <;> simp [grid]
    exact fun hu => hle hu
  · rintro ⟨a, b, rfl⟩
    let G := AddSubgroup.closure ({k, l} : Set Freq)
    have hk : k ∈ G := AddSubgroup.subset_closure (by simp)
    have hl : l ∈ G := AddSubgroup.subset_closure (by simp)
    have h : grid k l a b = a • k + b • l := by
      apply Prod.ext <;> simp [grid, zsmul_eq_mul]
    rw [h]
    exact G.add_mem (G.zsmul_mem hk a) (G.zsmul_mem hl b)

/-- Cramer's rule in both directions, over the integers. -/
theorem pair_unimodular (k l : Freq) :
    AddSubgroup.closure ({k, l} : Set Freq) = ⊤ ↔ wedge k l = 1 ∨ wedge k l = -1 := by
  constructor
  · intro h
    obtain ⟨a, b, hab⟩ := (span_pair k l (1, 0)).mp (by rw [h]; trivial)
    obtain ⟨c, d, hcd⟩ := (span_pair k l (0, 1)).mp (by rw [h]; trivial)
    have hdet : wedge k l * (a * d - b * c) = 1 := by
      calc
        _ = wedge (grid k l a b) (grid k l c d) := by simp only [wedge, grid]; ring
        _ = 1 := by rw [hab, hcd]; decide
    exact Int.eq_one_or_neg_one_of_mul_eq_one hdet
  · intro h
    have hd : wedge k l * wedge k l = 1 := by
      rcases h with h | h <;> rw [h] <;> norm_num
    apply top_unique
    intro x _
    apply (span_pair k l x).mpr
    refine ⟨wedge k l * wedge x l, wedge k l * wedge k x, ?_⟩
    apply Prod.ext
    · simp only [grid, wedge] at hd ⊢
      linear_combination x.1 * hd
    · simp only [grid, wedge] at hd ⊢
      linear_combination x.2 * hd

theorem pair_criterion (hk : k ≠ 0) (hl : l ≠ 0) :
    (∀ u, Reach {k, l} u) ↔
      (wedge k l = 1 ∨ wedge k l = -1) ∧ lenSq k ≠ lenSq l := by
  have hz : ∀ z ∈ ({k, l} : Set Freq), z ≠ 0 := by simp [hk, hl]
  rw [lattice_criterion hz, pair_unimodular]
  constructor
  · rintro ⟨hd, a, ha, b, hb, he⟩
    refine ⟨hd, ?_⟩
    intro heq
    have hsame : ∀ z ∈ ({k, l} : Set Freq), lenSq z = lenSq k := by
      intro z hz'
      rcases Set.mem_insert_iff.mp hz' with h | h
      · rw [h]
      · rw [Set.mem_singleton_iff.mp h, heq]
    exact he ((hsame a ha).trans (hsame b hb).symm)
  · rintro ⟨hd, he⟩
    exact ⟨hd, k, by simp, l, by simp, he⟩

/-- On a common circle, a mode must already have been present up to sign. -/
theorem circle_iff (r : ℤ) (hZ : ∀ z ∈ Z, lenSq z = r) :
    Reach Z u ↔ u = 0 ∨ u ∈ Z ∨ -u ∈ Z := by
  constructor
  · intro h
    induction h with
    | zero => exact Or.inl rfl
    | seed hk => exact Or.inr (Or.inl hk)
    | neg _ ih =>
      rcases ih with h | h | h
      · exact Or.inl (by rw [h, neg_zero])
      · exact Or.inr (Or.inr (by rwa [neg_neg]))
      · exact Or.inr (Or.inl h)
    | interact hx hy hd he _ _ =>
      obtain ⟨h₁, h₂⟩ := nonzero_pair hd
      exact (he ((hx.circle r hZ h₁).trans (hy.circle r hZ h₂).symm)).elim
  · rintro (rfl | h | h)
    · exact .zero
    · exact .seed h
    · simpa only [neg_neg] using (Reach.seed h).neg

theorem full_example (u : Freq) : Reach {(1, 0), (1, 1)} u :=
  (pair_criterion (k := (1, 0)) (l := (1, 1)) (by decide) (by decide)).mpr (by decide) u

theorem circle_example (u : Freq) :
    Reach {(1, 0), (0, 1)} u ↔
      u = 0 ∨ u ∈ ({(1, 0), (0, 1)} : Set Freq) ∨ -u ∈ ({(1, 0), (0, 1)} : Set Freq) := by
  apply circle_iff 1
  simp [lenSq]

theorem even_example (u : Freq) : Reach {(2, 0), (0, 1)} u ↔ 2 ∣ u.1 := by
  have s : Start {(2, 0), (0, 1)} (2, 0) (0, 1) :=
    ⟨.seed (by simp), .seed (by simp), by decide, by decide, by decide⟩
  rw [s.reach_iff_mem, span_pair]
  constructor
  · rintro ⟨a, b, rfl⟩
    exact ⟨a, by simp [grid, mul_comm]⟩
  · rintro ⟨a, ha⟩
    refine ⟨a, u.2, ?_⟩
    apply Prod.ext <;> simp [grid, ha, mul_comm]

end Planar.Fourier
end
