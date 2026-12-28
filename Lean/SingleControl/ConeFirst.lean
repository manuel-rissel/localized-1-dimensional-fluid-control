module
public import SingleControl.ConeTransition
public import Mathlib.Tactic.FieldSimp

/-! # The first strip from an actual half-line pulse -/

@[expose] public noncomputable section
namespace SingleControl.Cone
open Set MeasureTheory Filter SingleControl.Pulse
open scoped Topology ENNReal unitInterval
set_option maxHeartbeats 720000


/-- Initial and boundary values equal to zero force zero terminal data. -/
theorem Change.zero (c : Change) (hi : ∀ z : ℝ, 0 ≤ z → c.u 0 z = 0)
    (hw : ∀ t ∈ Icc (0:ℝ) 1, c.u t 0 = 0) {z : ℝ} (hz : 0 ≤ z) : c.u 1 z = 0 := by
  have hlim : Tendsto (fun K => c.parabola 0 K 1 z) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun K : ℝ => K) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [parabola,zero_mul] using h.mul_const
      ((c.wall 1 + c.width*z - 0)^2 + 2*c.width^2*1)
  apply abs_nonpos_iff.mp
  apply ge_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with K hK
  change 0 < K at hK
  have h : |c.u 1 z - 0| ≤ 0 + c.parabola 0 K 1 z := by
    apply c.compare hK _ _ ⟨zero_le_one,le_rfl⟩ hz
    · intro y hy
      rw [hi _ hy,sub_zero,abs_zero]
      positivity
    · intro t ht
      rw [hw _ ht,sub_zero,abs_zero]
      positivity
  simpa using h

namespace Transition

variable {a r d l : ℝ} {b : ℝ → ℝ}

/-- The waiting interval preceding the first motion contributes no heat. -/
theorem prior_zero (c : Cell b r) (hb : Shape b) (ha : 0 < a) (ha' : a ≤ 1)
    (hi : ∀ t ∈ Icc (0:ℝ) a, b t = 0) {z : ℝ} (hz : 0 ≤ z) : c.H a z = 0 := by
  have hpos : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  let f := Change.ofCell c hb 1 (le_refl (0:ℝ)) hpos (by
    rw [zero_add,Real.sq_sqrt ha.le]
    exact ha')
  have h0 : ∀ y : ℝ, 0 ≤ y → f.u 0 y = 0 := by
    intro y hy
    simpa only [f,Change.ofCell,mul_zero,add_zero,one_mul] using!
      c.init (Real.sqrt a * y) (mul_nonneg hpos.le hy)
  have h1 : ∀ t ∈ Icc (0:ℝ) 1, f.u t 0 = 0 := by
    intro t ht
    have ht' : a*t ∈ Icc (0:ℝ) a :=
      ⟨mul_nonneg ha.le ht.1,mul_le_of_le_one_right ha.le ht.2⟩
    simp only [f,Change.ofCell,Real.sq_sqrt ha.le,mul_zero,zero_add,one_mul,
      c.wall _ ⟨ht'.1,ht'.2.trans ha'⟩,hi _ ht']
  have h := f.zero h0 h1 (div_nonneg hz hpos.le)
  simpa only [f,Change.ofCell,Real.sq_sqrt ha.le,zero_add,mul_one,one_mul,
    mul_div_cancel₀ _ hpos.ne'] using h


/-- An admissible pulse with the prescribed first ramp in a slot of
duration l². The remainder of the pulse is arbitrary. -/
structure First (b : ℝ → ℝ) (a d l : ℝ) : Prop where
  admissible : Shape b
  pos : 0 < a
  length : 0 < l
  ends : a + l^2 ≤ 1
  before : ∀ t ∈ Icc (0:ℝ) a, b t = 0
  ramp : ∀ t ∈ Icc (0:ℝ) 1, b (a+l^2*t) = -(d/l^2) * ψ t

theorem First.location (h : First b a d l) (r : ℝ)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    Cell.wallPosition b r (a+l^2*t) = -(r*d)*P t := by
  have hc := h.admissible.smooth.continuous
  have hi : primitive b a = 0 := by
    rw [primitive,intervalIntegral.integral_of_le h.pos.le]
    exact setIntegral_eq_zero_of_forall_eq_zero (fun s hs => h.before s (Ioc_subset_Icc_self hs))
  let G := fun t : ℝ => primitive b (a+l^2*t)
  have hd : ∀ x ∈ Set.uIcc 0 t, HasDerivAt G (-d * ψ x) x := by
    intro x hx
    rw [uIcc_of_le ht.1] at hx
    have hp : HasDerivAt (primitive b) (b (a+l^2*x)) (a+l^2*x) :=
      intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
        (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
    convert! hp.comp x (((hasDerivAt_id' x).const_mul (l^2)).const_add a) using 1
    rw [h.ramp x ⟨hx.1,hx.2.trans ht.2⟩]
    have hl := h.length
    field_simp
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((continuous_const.mul smooth.continuous).intervalIntegrable 0 t)
  rw [intervalIntegral.integral_const_mul] at he
  change -d * P t = G t - G 0 at he
  simp only [G,mul_zero,add_zero,hi,sub_zero] at he
  rw [Cell.wallPosition,← he]
  ring


def First.change (h : First b a d l) (c : Cell b r) :=
  Change.ofCell c h.admissible (-(l^2)/d^2) h.pos.le h.length h.ends

theorem First.start_empty (h : First b a d l) (c : Cell b r)
    (z : ℝ) (hz : 0 ≤ z) : (h.change c).u 0 z = 0 := by
  have ha := (le_add_of_nonneg_right (sq_nonneg l) (a := a)).trans h.ends
  have hl := h.length
  simp only [change,Change.ofCell,mul_zero,add_zero,
    prior_zero c h.admissible h.pos ha h.before (mul_nonneg hl.le hz)]

theorem First.data (h : First b a d l) (c : Cell b r) (hd : 0 < d)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : (h.change c).u t 0 = ψ t / d := by
  change -(l^2)/d^2 * c.H (a+l^2*t) (l*0) = _
  rw [mul_zero,c.wall _ (Change.time_closed h.pos.le h.ends ht),h.ramp t ht]
  have hl := h.length
  field_simp

/-- The first ramp limit, directly for scaled solutions of the physical
cell problem. The conclusion is pointwise for every real position. -/
theorem first_cell_limit {ι : Type*} {L : Filter ι}
    {B : ι → ℝ → ℝ} {w : ι → ℝ} (h : ∀ i, First (B i) a d (w i))
    (c : ∀ i, Cell (B i) r) (hd : 0 < d) (hl : Tendsto w L (𝓝 0))
    (x : ℝ) :
    Tendsto (fun i => ((h i).change (c i)).final x) L
      (𝓝 (if 0 < r then W r d x else 0)) :=
  first_limit hd (fun i => (h i).start_empty (c i))
    (fun i _ ht => (h i).location r ht) (fun i => (h i).data (c i) hd) hl x


end Transition
end SingleControl.Cone
