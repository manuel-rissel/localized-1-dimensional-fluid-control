module
public import SingleControl.ConeRestriction

/-! # Stationary heat evolution in the physical coordinate -/

@[expose] public noncomputable section
namespace SingleControl.Cone
open Set MeasureTheory Filter Real
open scoped Topology ENNReal unitInterval
set_option maxHeartbeats 720000


open SingleControl.Pulse

/-- Extension from the half-line with left endpoint p. -/
def physical (p : ℝ) (g : ℝ → ℝ) (x : ℝ) := if p < x then g (x-p) else 0

def heatStep (p t : ℝ) (g : ℝ → ℝ) :=
  physical p (Kernel.response (Kernel.odd (fun y => g (p+y))) t)

def LocalAE (f : ℕ → ℝ → ℝ) (g : ℝ → ℝ) : Prop :=
  ∀ᵐ x ∂volume, LocalLimit f x (g x)

variable {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {p M t : ℝ}

theorem LocalAE.halfline (h : LocalAE (fun i => physical p (f i)) g) :
    ∀ᵐ y ∂volume.restrict (Ioi (0:ℝ)), Tendsto (fun i => f i y) atTop (𝓝 (g (p+y))) := by
  have h' : ∀ᵐ y ∂volume,
      LocalLimit (fun i => physical p (f i)) (p+y) (g (p+y)) := by
    apply ae_of_ae_map (f := fun y => p+y) (μ := volume)
      (p := fun y => LocalLimit (fun i => physical p (f i)) y (g y))
      (measurable_const.add measurable_id).aemeasurable
    rw [Measure.IsAddLeftInvariant.map_add_left_eq_self]
    exact h
  filter_upwards [h'.filter_mono (ae_mono Measure.restrict_le_self),
    ae_restrict_mem measurableSet_Ioi] with y hy hy'
  simpa only [physical,ite_eq_left (lt_add_of_pos_right p hy'.out),add_sub_cancel_left]
    using hy.tendsto

theorem stationary_ae {b : ℕ → ℝ → ℝ} {r : ℝ} {a l m : ℕ → ℝ}
    (c : ∀ i, Cell (b i) r) (hb : ∀ i, Shape (b i))
    (ha : ∀ i, 0 ≤ a i) (hl : ∀ i, 0 < l i) (he : ∀ i, a i + (l i)^2 ≤ 1)
    (hw : ∀ i, ∀ t ∈ Icc (a i) (a i+(l i)^2), b i t = 0)
    (hdec : ∀ i, ∀ y : ℝ, 0 ≤ y → |m i * (c i).H (a i) y| ≤ M * exp (-y))
    (hdata : LocalAE (fun i => physical p (fun y => m i * (c i).H (a i) y)) g)
    (ht : 0 < t) (hu : Tendsto (fun i => (l i)^2) atTop (𝓝 t)) :
    LocalAE (fun i => physical p (fun y => m i * (c i).H (a i+(l i)^2) y))
      (heatStep p t g) := by
  have hn : ∀ᵐ x : ℝ ∂volume, x ≠ p := by rw [ae_iff]; simp
  filter_upwards [hn] with x hx
  intro ε hε
  rcases lt_or_gt_of_ne hx with h|h
  · refine ⟨p-x,sub_pos.mpr h,Eventually.of_forall fun i y hy => ?_⟩
    have hy' : ¬ p < y := by linarith [(abs_lt.mp hy).2]
    simpa only [heatStep,physical,ite_eq_right h.not_gt,ite_eq_right hy',sub_zero,abs_zero]
      using hε.le
  · obtain ⟨η,hη,he'⟩ := Kernel.stationary_local c hb ha hl he hw hdec hdata.halfline
      ht hu (sub_pos.mpr h) ε hε
    refine ⟨min η (x-p),lt_min hη (sub_pos.mpr h),?_⟩
    filter_upwards [he'] with i hi
    intro y hy
    have hy' : p < y := by linarith [(abs_lt.mp (lt_min_iff.mp hy).2).1]
    have hh : |y-p-(x-p)| < η := by rw [sub_sub_sub_cancel_right]; exact (lt_min_iff.mp hy).1
    simpa only [heatStep,physical,ite_eq_left h,ite_eq_left hy'] using hi _ hh


namespace Change

variable {B : ℝ → ℝ} {r a l m : ℝ}

theorem initial_eq (c : Cell B r) (hB : Shape B) (ha : 0 ≤ a)
    (hl : 0 < l) (he : a+l^2 ≤ 1) (hp : Cell.wallPosition B r a = p) :
    (ofCell c hB m ha hl he).initial = physical p (fun z => m*c.H a z) := by
  funext x
  simp only [initial,physical,ofCell,mul_zero,add_zero,hp,mul_div_cancel₀ _ hl.ne']

theorem final_eq (c : Cell B r) (hB : Shape B) (ha : 0 ≤ a)
    (hl : 0 < l) (he : a+l^2 ≤ 1) (hp : Cell.wallPosition B r (a+l^2) = p) :
    (ofCell c hB m ha hl he).final = physical p (fun z => m*c.H (a+l^2) z) := by
  funext x
  simp only [final,physical,ofCell,mul_one,hp,mul_div_cancel₀ _ hl.ne']

end Change

/-- A change of level between two arbitrary positions, directly for
actual cells. This result composes with `stationary_ae`. -/
theorem moving_ae {b : ℕ → ℝ → ℝ} {r q : ℝ} {a l m : ℕ → ℝ}
    (c : ∀ i, Cell (b i) r) (hb : ∀ i, Shape (b i))
    (ha : ∀ i, 0 ≤ a i) (hl : ∀ i, 0 < l i) (he : ∀ i, a i + (l i)^2 ≤ 1)
    (hp : ∀ i, Cell.wallPosition (b i) r (a i) = p)
    (hq : ∀ i, Cell.wallPosition (b i) r (a i + (l i)^2) = q)
    (hs : ∀ i, ∀ t ∈ Icc (a i) (a i+(l i)^2), Cell.wallPosition (b i) r t ≤ max p q)
    (hw : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ t ∈ Icc (a i) (a i+(l i)^2), |m i*b i t| ≤ ε)
    (hM : 0 < M) (hdec : ∀ i, ∀ y : ℝ, 0 ≤ y → |m i * (c i).H (a i) y| ≤ M)
    (hdata : LocalAE (fun i => physical p (fun y => m i * (c i).H (a i) y)) g)
    (hu : Tendsto l atTop (𝓝 0)) :
    LocalAE (fun i => physical q (fun y => m i * (c i).H (a i+(l i)^2) y))
      (Change.cut p q g) := by
  let f (i : ℕ) := Change.ofCell (c i) (hb i) (m i) (ha i) (hl i) (he i)
  have hf (i : ℕ) : (f i).initial = physical p (fun y => m i * (c i).H (a i) y) :=
    Change.initial_eq _ _ _ _ _ (hp i)
  have hf' (i : ℕ) : (f i).final = physical q (fun y => m i * (c i).H (a i+(l i)^2) y) :=
    Change.final_eq _ _ _ _ _ (hq i)
  have ht (i : ℕ) (s : ℝ) (h : s ∈ Icc (0:ℝ) 1) :
      a i+(l i)^2*s ∈ Icc (a i) (a i+(l i)^2) :=
    ⟨le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) h.1),
      add_le_add le_rfl (mul_le_of_le_one_right (sq_nonneg _) h.2)⟩
  simp_rw [← hf] at hdata
  simp_rw [← hf']
  refine Change.cut_ae (f := f) ?_ ?_ (fun i s h => hs _ _ (ht i s h)) hu hM ?_ ?_ hdata
  · exact fun i => by simpa only [f,Change.ofCell,mul_zero,add_zero] using hp i
  · exact fun i => by simpa only [f,Change.ofCell,mul_one] using hq i
  · intro i z hz
    simpa only [f,Change.ofCell,mul_zero,add_zero] using hdec i _ (mul_nonneg (hl i).le hz)
  · intro ε hε
    filter_upwards [hw ε hε] with i hi
    intro s h
    simp only [f,Change.ofCell,mul_zero,(c i).wall _ (Change.time_closed (ha i) (he i) h)]
    exact hi _ (ht i s h)

end SingleControl.Cone
