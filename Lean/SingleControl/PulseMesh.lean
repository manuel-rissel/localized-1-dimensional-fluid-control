module

public import SingleControl.Pulse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# A floor in the mesh widths and disjoint ordinary pulses

There are m shapes, one slot per shape in each cell. The phase at
the end of slot j is (j+1)/(m+1). The radius is h(g+h), so even
a vanishing weight gives a well-defined pulse of radius h².
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse
open Set MeasureTheory Filter Topology LocalizedBoundary

variable {ι : Type*} [Fintype ι] {p : ι → Slot} {Δ T : ℝ} {a : ℝ → ℝ}

/-- Add a whole train to a background without changing the final integral. -/
theorem Packed.background (hp : Packed T Δ p) (ha : Control T Δ a) :
    Control T Δ (a + train p) ∧ primitive (a + train p) T = primitive a T := by
  refine ⟨⟨ha.smooth.add hp.control.smooth,ha.compact.add hp.control.compact,
    (tsupport_add a (train p)).trans (union_subset ha.support hp.control.support)⟩,?_⟩
  simp only [primitive,Pi.add_apply]
  rw [intervalIntegral.integral_add (ha.smooth.continuous.intervalIntegrable _ _)
    (hp.control.smooth.continuous.intervalIntegrable _ _),hp.zero,add_zero]

theorem Packed.perturbation (hp : Packed T Δ p) (ha : Control T Δ a)
    {B : ℝ} (hB : 0 ≤ B) (hb : ∀ i, (p i).bound ≤ B) (t : ℝ) :
    |primitive (a + train p) t - primitive a t| ≤ B := by
  simp only [primitive,Pi.add_apply]
  rw [intervalIntegral.integral_add (ha.smooth.continuous.intervalIntegrable _ _)
    (hp.control.smooth.continuous.intervalIntegrable _ _),add_sub_cancel_left]
  exact hp.bound hB hb t

/-- The finite list, with a common bound G for the nonnegative weights. -/
structure ListData (m : ℕ) where
  shape : Fin m → ℝ → ℝ
  valid : ∀ j, Shape (shape j)
  A : Fin m → ℝ
  rate : Fin m → ℝ → ℝ
  G : ℝ
  nonneg : 0 ≤ G
  weights : ∀ j t, rate j t ∈ Icc 0 G

namespace ListData
variable {m n : ℕ} (d : ListData m) {h x : ℝ}

def coefficient : ℝ :=
  (d.G + 1) * ∑ j, |d.A j| * mass (d.shape j)

theorem coeff_nonneg : 0 ≤ d.coefficient :=
  mul_nonneg (add_nonneg d.nonneg zero_le_one)
    (Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (mass_nonneg _))

def label (i : Fin n × Fin m) : ℕ := i.1.val * (m+1) + (i.2.val+1)

theorem label_between (i : Fin n × Fin m) :
    i.1.val * (m+1) < label i ∧ label i < (i.1.val+1)*(m+1) := by
  unfold label
  rw [Nat.add_mul,Nat.one_mul]
  have := i.2.isLt
  omega

theorem label_lt {i j : Fin n × Fin m} (hij : i.1.val < j.1.val) : label i < label j :=
  (label_between i).2.trans_le ((Nat.mul_le_mul_right _ hij).trans (label_between j).1.le)

theorem label_injective : Function.Injective (@label m n) := by
  intro i j hij
  have h : i.1.val = j.1.val := le_antisymm
    (le_of_not_gt fun h => (label_lt h).ne hij.symm)
    (le_of_not_gt fun h => (label_lt h).ne hij)
  refine Prod.ext (Fin.ext h) (Fin.ext ?_)
  unfold label at hij
  rw [h] at hij
  omega

def spacing (m : ℕ) (h : ℝ) : ℝ := h / (m+1)

def ending (x h : ℝ) (i : Fin n × Fin m) : ℝ := x + spacing m h * (label i:ℝ)

theorem phase_eq (x h : ℝ) (i : Fin n × Fin m) :
    ending x h i = x + h * (i.1.val + (i.2.val + 1 : ℝ) / (m+1)) := by
  unfold ending spacing label
  push_cast
  have h₀ : (m:ℝ)+1 ≠ 0 := by positivity
  field_simp

def slots (x h : ℝ) (hh : 0 < h) (i : Fin n × Fin m) : Slot where
  shape := d.shape i.2
  valid := d.valid i.2
  A := d.A i.2
  r := h * (d.rate i.2 (ending x h i) + h)
  pos := mul_pos hh (add_pos_of_nonneg_of_pos (d.weights _ _).1 hh)
  stop := ending x h i

theorem radius_bounds (x : ℝ) (hh : 0 < h) (h₁ : h ≤ 1) (i : Fin n × Fin m) :
    h^2 ≤ (d.slots x h hh i).r ∧ (d.slots x h hh i).r ≤ h * (d.G+1) := by
  have hw := d.weights i.2 (ending x h i)
  rw [sq]
  exact ⟨mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hw.1) hh.le,
    mul_le_mul_of_nonneg_left (add_le_add hw.2 h₁) hh.le⟩

theorem slot_bound (x : ℝ) (hh : 0 < h) (h₁ : h ≤ 1) (i : Fin n × Fin m) :
    (d.slots x h hh i).bound ≤ h * d.coefficient := by
  have hmass := mass_nonneg (d.shape i.2)
  have hsum : |d.A i.2| * mass (d.shape i.2) ≤ ∑ j, |d.A j| * mass (d.shape j) :=
    Finset.single_le_sum (f := fun j => |d.A j| * mass (d.shape j))
      (fun _ _ => mul_nonneg (abs_nonneg _) (mass_nonneg _)) (Finset.mem_univ _)
  have hhG := mul_nonneg hh.le (add_nonneg d.nonneg zero_le_one)
  unfold coefficient Slot.bound
  calc
    _ ≤ |d.A i.2| * (h * (d.G + 1)) * mass (d.shape i.2) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (d.radius_bounds x hh h₁ i).2 (abs_nonneg _)) hmass
    _ = (h * (d.G+1)) * (|d.A i.2| * mass (d.shape i.2)) := by ring
    _ ≤ _ := by rw [mul_assoc h]; exact mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hsum (add_nonneg d.nonneg zero_le_one)) hh.le

def Fine (h : ℝ) : Prop := h ≤ 1 ∧ h * (d.G + 1)^2 ≤ 1 / (2 * (m+1))

theorem duration (x : ℝ) (hh : 0 < h) (hf : d.Fine h) (i : Fin n × Fin m) :
    (d.slots x h hh i).r ^ 2 ≤ spacing m h / 2 := by
  calc
    _ ≤ (h * (d.G + 1))^2 :=
      pow_le_pow_left₀ (d.slots x h hh i).pos.le (d.radius_bounds x hh hf.1 i).2 _
    _ = h * (h * (d.G + 1)^2) := by ring
    _ ≤ h * (1 / (2 * (m+1))) := mul_le_mul_of_nonneg_left hf.2 hh.le
    _ = _ := by
      unfold spacing
      have h₀ : (m:ℝ)+1 ≠ 0 := by positivity
      field_simp

theorem ordering (x : ℝ) (hh : 0 < h) (hf : d.Fine h)
    {i j : Fin n × Fin m} (hij : label i < label j) :
    (d.slots x h hh i).stop + spacing m h / 2 ≤
      (d.slots x h hh j).stop - (d.slots x h hh j).r^2 := by
  have hd : 0 < spacing m h := by unfold spacing; positivity
  have hcast : (label i:ℝ) + 1 ≤ (label j:ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hij)
  have he : ending x h i + spacing m h ≤ ending x h j := by
    unfold ending
    linarith [mul_le_mul_of_nonneg_left hcast hd.le]
  change ending x h i + _ ≤ ending x h j - _
  linarith [d.duration x hh hf j]

theorem separated (x : ℝ) (hh : 0 < h) (hf : d.Fine h) :
    Pairwise (fun (i j : Fin n × Fin m) =>
      Disjoint (d.slots x h hh i).window (d.slots x h hh j).window) := by
  have hd : 0 < spacing m h := by unfold spacing; positivity
  have hlt : ∀ i j : Fin n × Fin m, label i < label j →
      Disjoint (d.slots x h hh i).window (d.slots x h hh j).window := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro z hi hj
    linarith [hi.2,hj.1,d.ordering x hh hf hij]
  intro i j hij
  have hneq : label i ≠ label j := fun h => hij (label_injective h)
  exact (lt_or_gt_of_ne hneq).elim (hlt i j) (fun hji => (hlt j i hji).symm)

theorem endpoints (x : ℝ) (hh : 0 < h) (hf : d.Fine h) (i : Fin n × Fin m) :
    x + spacing m h / 2 ≤ (d.slots x h hh i).stop - (d.slots x h hh i).r^2 ∧
    (d.slots x h hh i).stop + spacing m h ≤ x + n * h := by
  have hd : 0 < spacing m h := by unfold spacing; positivity
  have hlow : (1:ℝ) ≤ label i := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.zero_le _ |>.trans_lt (label_between i).1)
  have hu : label i + 1 ≤ n * (m+1) :=
    Nat.succ_le_of_lt ((label_between i).2.trans_le (Nat.mul_le_mul_right _ i.1.isLt))
  have hu' : (label i:ℝ)+1 ≤ (n:ℝ) * (m+1) := by exact_mod_cast hu
  have hid : spacing m h * ((n:ℝ)*(m+1)) = n*h := by
    unfold spacing
    have h₀ : (m:ℝ)+1 ≠ 0 := by positivity
    field_simp
  change x + _ ≤ x + spacing m h * (label i:ℝ) - _ ∧
    x + spacing m h * (label i:ℝ) + _ ≤ _
  constructor
  · linarith [d.duration x hh hf i,mul_le_mul_of_nonneg_left hlow hd.le]
  · linarith [mul_le_mul_of_nonneg_left hu' hd.le]

theorem packed (hh : 0 < h) (hf : d.Fine h) (hx : 0 ≤ x)
    (ha : T - Δ ≤ x) (he : x + n * h ≤ T) :
    Packed T Δ (d.slots (n := n) x h hh) := by
  have hd : 0 < spacing m h := by unfold spacing; positivity
  refine ⟨fun i => ?_,fun i => Ioo_subset_Ioo ?_ ?_,d.separated x hh hf⟩
  · linarith [(d.endpoints x hh hf i).1]
  · linarith [(d.endpoints x hh hf i).1]
  · linarith [(d.endpoints x hh hf i).2]

theorem eventually_fine (width : ℝ) :
    ∀ᶠ n : ℕ in atTop, d.Fine (width / n) := by
  have ht : Tendsto (fun n : ℕ => width / n) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.const_div_atTop width
  have ht' : Tendsto (fun n : ℕ => width / n * (d.G + 1)^2) atTop (𝓝 0) := by
    simpa using ht.mul_const ((d.G + 1)^2)
  have hpos : (0:ℝ) < 1 / (2 * (m+1)) := by positivity
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one), ht'.eventually (gt_mem_nhds hpos)]
    with n hn hn' using ⟨hn.le,hn'.le⟩

/-- Actual mesh construction. The exact invariant and the error tolerance
hold for every sufficiently fine mesh, uniformly in physical time. -/
theorem ordinary (ha : Control T Δ a) {width ε : ℝ} (hw : 0 < width) (hε : 0 < ε)
    (hx : 0 ≤ x) (hstart : T-Δ ≤ x) (hstop : x + width ≤ T) :
    ∀ᶠ n : ℕ in atTop, ∃ hh : 0 < width / (n:ℝ),
      let p := d.slots (n := n) x (width / n) hh
      Packed T Δ p ∧ Control T Δ (a + train p) ∧
        primitive (a + train p) T = primitive a T ∧
        ∀ t, |primitive (a + train p) t - primitive a t| < ε := by
  have ht : Tendsto (fun n : ℕ => width / n * d.coefficient) atTop (𝓝 0) := by
    simpa using (tendsto_natCast_atTop_atTop.const_div_atTop width).mul_const d.coefficient
  filter_upwards [eventually_gt_atTop 0,d.eventually_fine width,ht.eventually (gt_mem_nhds hε)]
    with n hn hf hbound
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hh := div_pos hw hn'
  have he : x + n * (width / n) ≤ T := by rwa [mul_div_cancel₀ _ hn'.ne']
  have hp := d.packed hh hf hx hstart he
  exact ⟨hh,hp,(hp.background ha).1,(hp.background ha).2,fun t =>
    (hp.perturbation ha (mul_nonneg hh.le d.coeff_nonneg)
      (d.slot_bound x hh hf.1) t).trans_lt hbound⟩

end ListData
end SingleControl.Pulse
