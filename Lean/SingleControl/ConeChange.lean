module
public import SingleControl.PulseMoving
public import SingleControl.PulseComparison
public import Mathlib.Tactic.FieldSimp

/-! # A short change of the moving half-line -/

@[expose] public noncomputable section
namespace SingleControl.Cone
open Set MeasureTheory Filter Real SingleControl.Pulse
open scoped Topology ENNReal unitInterval
set_option maxHeartbeats 720000


/-- A change lasting λ² in physical time, written on a unit interval.
The physical position corresponding to z is wall(t) + λz. -/
structure Change where
  width : ℝ
  pos : 0 < width
  wall : ℝ → ℝ
  drift : ℝ → ℝ
  wc : Continuous wall
  dw : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt wall (width * drift t) t
  u : ℝ → ℝ → ℝ
  uz : ℝ → ℝ → ℝ
  cont : Continuous (Function.uncurry u)
  bound : ∃ M : ℝ, ∀ t ∈ Icc (0:ℝ) 1, ∀ z : ℝ, 0 ≤ z → |u t z| ≤ M
  space : ∀ t ∈ Ioo (0:ℝ) 1, ∀ z : ℝ, 0 < z → HasDerivAt (u t) (uz t z) z
  heat : ∀ t ∈ Ioo (0:ℝ) 1, ∀ z : ℝ, 0 < z →
    ∃ v : ℝ, HasDerivAt (fun s => u s z) v t ∧
      HasDerivAt (uz t) (v - drift t * uz t z) z

namespace Change

variable {b : ℝ → ℝ} {a r l : ℝ}

theorem time_closed (ha : 0 ≤ a) (he : a + l^2 ≤ 1)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : a + l^2 * t ∈ Icc (0:ℝ) 1 :=
  ⟨add_nonneg ha (mul_nonneg (sq_nonneg _) ht.1),by
    linarith [mul_le_of_le_one_right (sq_nonneg l) ht.2]⟩

theorem time_open (ha : 0 ≤ a) (hl : 0 < l) (he : a + l^2 ≤ 1)
    {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : a + l^2 * t ∈ Ioo (0:ℝ) 1 :=
  ⟨add_pos_of_nonneg_of_pos ha (mul_pos (sq_pos_of_pos hl) ht.1),by
    linarith [mul_lt_of_lt_one_right (sq_pos_of_pos hl) ht.2]⟩

/-- Rescaling any time slot of a classical pulse. The factor m may have
either sign and may depend on the slot. -/
def ofCell (c : Cell b r) (hb : Shape b) (m : ℝ)
    (ha : 0 ≤ a) (hl : 0 < l) (he : a+l^2 ≤ 1) : Change where
  width := l
  pos := hl
  wall t := Cell.wallPosition b r (a+l^2*t)
  drift t := l * (r*b (a+l^2*t))
  wc := by
    have hc : Continuous (primitive b) := intervalIntegral.continuous_primitive
      hb.smooth.continuous.intervalIntegrable 0
    exact continuous_const.mul (hc.comp (continuous_const.add (continuous_const.mul continuous_id)))
  dw := by
    intro t ht
    have hc := hb.smooth.continuous
    have hp : HasDerivAt (primitive b) (b (a+l^2*t)) (a+l^2*t) :=
      intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
        (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
    convert (hp.const_mul r).comp t (((hasDerivAt_id' t).const_mul (l^2)).const_add a) using 1
    · rfl
    ring
  u t z := m * c.H (a+l^2*t) (l*z)
  uz t z := m * (c.Hz (a+l^2*t) (l*z) * l)
  cont := continuous_const.mul (c.cont.comp (show Continuous
    (fun p : ℝ × ℝ => (a+l^2*p.1,l*p.2)) by fun_prop))
  bound := by
    refine ⟨|m| * c.C,?_⟩
    intro t ht z hz
    have hz' := mul_nonneg hl.le hz
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (((c.decay _ (time_closed ha he ht) _ hz').1).trans
      (mul_le_of_le_one_right c.nonneg (exp_le_one_iff.mpr (neg_nonpos.mpr hz')))) (abs_nonneg _)
  space := by
    intro t ht z hz
    simpa only [mul_one] using!
      (((c.space _ (time_closed ha he (Ioo_subset_Icc_self ht)) _ (mul_pos hl hz)).comp z
        ((hasDerivAt_id' z).const_mul l)).const_mul m)
  heat := by
    intro t ht z hz
    have ht' := time_open ha hl he ht
    have h₁ := ((c.time _ ht' _ (mul_pos hl hz)).comp t
      (((hasDerivAt_id' t).const_mul (l^2)).const_add a)).const_mul m
    have h₂ := (((c.pde _ (Ioo_subset_Icc_self ht') _ (mul_pos hl hz)).comp z
      ((hasDerivAt_id' z).const_mul l)).mul_const l).const_mul m
    refine ⟨_,h₁,?_⟩
    convert h₂ using 1
    · rfl
    ring


variable (c : Change)

/-- The comparison parabola solves the drift equation exactly. -/
def parabola (x K t z : ℝ) :=
  K * ((c.wall t + c.width*z - x)^2 + 2*c.width^2*t)

def slope (x K t z : ℝ) := K * (2*(c.wall t + c.width*z - x)*c.width)

theorem parabola_space (x K t z : ℝ) :
    HasDerivAt (c.parabola x K t) (c.slope x K t z) z := by
  have h := (((((hasDerivAt_id' z).const_mul c.width).const_add (c.wall t)).sub_const x).pow 2)
  have h' := (h.add_const (2*c.width^2*t)).const_mul K
  simpa [parabola,slope] using! h'

theorem parabola_time (x K z : ℝ) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fun s => c.parabola x K s z)
      (c.drift t * c.slope x K t z + 2*K*c.width^2) t := by
  have h := ((((c.dw t ht).add_const (c.width*z)).sub_const x).pow 2)
  have h' := (h.add ((hasDerivAt_id' t).const_mul (2*c.width^2))).const_mul K
  convert! h' using 1
  unfold slope
  norm_num
  ring

theorem slope_space (x K t z : ℝ) :
    HasDerivAt (c.slope x K t) (2*K*c.width^2) z := by
  have h := (((hasDerivAt_id' z).const_mul c.width).const_add (c.wall t)).sub_const x
  convert! (((h.const_mul 2).mul_const c.width).const_mul K) using 1
  ring

theorem parabola_tail {x K : ℝ} (hK : 0 < K) (B : ℝ) :
    ∀ᶠ R : ℝ in atTop, ∀ t ∈ Icc (0:ℝ) 1, B ≤ c.parabola x K t R := by
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0:ℝ) 1) c.wc.continuousOn
  have ht : Tendsto (fun R : ℝ => c.width * R) atTop atTop :=
    tendsto_id.const_mul_atTop c.pos
  filter_upwards [ht.eventually (eventually_ge_atTop (M+x+√(B/K)))] with R hR
  intro t ht
  have hm := hM t ht
  rw [Real.norm_eq_abs] at hm
  have h' : √(B/K) ≤ c.wall t+c.width*R-x := by linarith [(abs_le.mp hm).1]
  have hh := (sqrt_le_iff.mp h').2
  rw [parabola,mul_comm,← div_le_iff₀ hK]
  exact hh.trans (le_add_of_nonneg_right (mul_nonneg (by positivity) ht.1))


/-- Local control of the initial and wall data by a parabola yields a
pointwise estimate through the change of level. -/
theorem compare {x v ε K : ℝ} (hK : 0 < K)
    (hi : ∀ z : ℝ, 0 ≤ z → |c.u 0 z - v| ≤ ε + K * (c.wall 0 + c.width*z - x)^2)
    (hw : ∀ t ∈ Icc (0:ℝ) 1, |c.u t 0 - v| ≤ ε + K * (c.wall t - x)^2)
    {t z : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hz : 0 ≤ z) :
    |c.u t z - v| ≤ ε + c.parabola x K t z := by
  have hs (m : ℝ) (hm : |m| = 1) : m * (c.u t z - v) ≤ ε + c.parabola x K t z := by
    have hle (s y : ℝ) : m * (c.u s y - v) ≤ |c.u s y - v| :=
      (le_abs_self _).trans_eq (by rw [abs_mul,hm,one_mul])
    apply sub_nonpos.mp
    apply maximum_halfline
      (u := fun s y => m * (c.u s y - v) - (ε + c.parabola x K s y))
      (uz := fun s y => m * c.uz s y - c.slope x K s y) _ _ _ _ _ _ ht hz
    · have hc := c.cont
      change Continuous (fun p : ℝ × ℝ => m * (Function.uncurry c.u p - v) -
        (ε + c.parabola x K p.1 p.2))
      have hw' := c.wc
      unfold parabola
      fun_prop
    · intro y hy
      exact sub_nonpos.mpr ((hle _ _).trans (by simpa [parabola] using hi y hy))
    · intro s h
      apply sub_nonpos.mpr
      refine (hle _ _).trans ((hw s h).trans ?_)
      simp only [parabola,mul_zero,add_zero]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right (mul_nonneg (by positivity) h.1)) hK.le)
    · intro δ hδ
      obtain ⟨M,hM⟩ := c.bound
      filter_upwards [c.parabola_tail (x := x) hK (M+|v|-ε),eventually_ge_atTop (0:ℝ)]
        with R hR hR'
      intro s h
      linarith [hR s h, hM s h R hR', hle s R, abs_sub (c.u s R) v]
    · intro s hs y hy
      exact (((c.space s hs y hy).sub_const v).const_mul m).sub
        ((c.parabola_space x K s y).const_add ε)
    · intro s hs y hy hcrit
      obtain ⟨a,ha,hb⟩ := c.heat s hs y hy
      refine ⟨_,_,((ha.sub_const v).const_mul m).sub
        ((c.parabola_time x K y hs).const_add ε),
        (hb.const_mul m).sub (c.slope_space x K s y),?_⟩
      linarith [congrArg (c.drift s * ·) hcrit]
  exact abs_le.mpr ⟨by linarith [hs (-1) (by norm_num)],by simpa using hs 1 (by norm_num)⟩


/-- A local estimate on the parabolic boundary implies a global
comparison by letting the quadratic term absorb distant data. -/
theorem local_estimate {x v A η ε : ℝ} (hε : 0 ≤ ε) (hη : 0 < η) (hA : 0 < A)
    (hi : ∀ z : ℝ, 0 ≤ z → |c.u 0 z - v| ≤ A ∧
      (|c.wall 0 + c.width*z - x| < η → |c.u 0 z - v| ≤ ε))
    (hw : ∀ t ∈ Icc (0:ℝ) 1, |c.u t 0 - v| ≤ A ∧
      (|c.wall t - x| < η → |c.u t 0 - v| ≤ ε))
    {z : ℝ} (hz : 0 ≤ z) :
    |c.u 1 z - v| ≤ ε + c.parabola x (A/η^2) 1 z := by
  have hK : 0 < A/η^2 := by positivity
  have h (y w : ℝ) (h : |y| ≤ A ∧ (|w| < η → |y| ≤ ε)) :
      |y| ≤ ε + A/η^2 * w^2 := by
    rcases lt_or_ge |w| η with h'|h'
    · exact (h.2 h').trans (le_add_of_nonneg_right (by positivity))
    · have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hη.le h' 2) hK.le
      rw [div_mul_cancel₀ _ (sq_pos_of_pos hη).ne',sq_abs] at hh
      exact h.1.trans (hh.trans (le_add_of_nonneg_left hε))
  exact c.compare hK (fun y hy => h _ _ (hi y hy)) (fun s hs => h _ _ (hw s hs))
    ⟨zero_le_one,le_rfl⟩ hz

variable {ι : Type*} {L : Filter ι} {f : ι → Change} {x v M : ℝ}

/-- Initial values and wall data are uniformly bounded, and converge
locally to the value v near the physical point x. -/
def LocalData (f : ι → Change) (L : Filter ι) (x v : ℝ) : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ ∀ᶠ i in L,
    (∀ z : ℝ, 0 ≤ z → |(f i).u 0 z - v| ≤ A ∧
      (|(f i).wall 0 + (f i).width*z - x| < η → |(f i).u 0 z - v| ≤ ε)) ∧
    (∀ t ∈ Icc (0:ℝ) 1, |(f i).u t 0 - v| ≤ A ∧
      (|(f i).wall t - x| < η → |(f i).u t 0 - v| ≤ ε))

/-- No control of the wall speed is required as the duration shrinks. -/
theorem short_limit (h : LocalData f L x v)
    (hl : Tendsto (fun i => (f i).width) L (𝓝 0))
    {z : ι → ℝ} (hz : ∀ᶠ i in L, 0 ≤ z i)
    (hx : Tendsto (fun i => (f i).wall 1 + (f i).width * z i) L (𝓝 x)) :
    Tendsto (fun i => (f i).u 1 (z i)) L (𝓝 v) := by
  obtain ⟨A,hA,h⟩ := h
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨η,hη,hh⟩ := h _ (half_pos hε)
  have ht : Tendsto (fun i => (f i).parabola x (A/η^2) 1 (z i)) L (𝓝 0) := by
    have h' := (tendsto_const_nhds (x := A/η^2)).mul
      (((hx.sub_const x).pow 2).add (((hl.pow 2).const_mul 2).mul_const 1))
    simpa only [parabola,sub_self,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_mul,add_zero]
      using h'
  filter_upwards [ht.eventually_lt_const (half_pos hε),hh,hz] with i ht hi hz
  rw [Real.dist_eq]
  linarith [(f i).local_estimate (half_pos hε).le hη hA hi.1 hi.2 hz]

/-- Terminal value extended by zero to the left of the current wall. -/
def final (x : ℝ) : ℝ :=
  if c.wall 1 < x then c.u 1 ((x - c.wall 1)/c.width) else 0

theorem final_limit (h : LocalData f L x v)
    (hl : Tendsto (fun i => (f i).width) L (𝓝 0))
    (hx : ∀ᶠ i in L, (f i).wall 1 < x) :
    Tendsto (fun i => (f i).final x) L (𝓝 v) := by
  let z := fun i => (x - (f i).wall 1)/(f i).width
  have hz : ∀ᶠ i in L, 0 ≤ z i :=
    hx.mono fun i hi => div_nonneg (sub_nonneg.mpr hi.le) (f i).pos.le
  have he : Tendsto (fun i => (f i).wall 1 + (f i).width * z i) L (𝓝 x) := by
    apply tendsto_const_nhds.congr'
    exact Eventually.of_forall fun i => by simp [z,mul_div_cancel₀ _ (f i).pos.ne']
  apply (short_limit h hl hz he).congr'
  filter_upwards [hx] with i hi
  exact (ite_eq_left hi).symm


/-- The first change. A fixed continuous target W agrees with both the
initial data and the value read off at the moving wall. -/
theorem creation {W : ℝ → ℝ} (hc : ContinuousAt W x)
    (hb : ∀ y, |W y| ≤ M)
    (hi : ∀ᶠ i in L, ∀ z : ℝ, 0 ≤ z →
      (f i).u 0 z = W ((f i).wall 0 + (f i).width*z))
    (hw : ∀ᶠ i in L, ∀ t ∈ Icc (0:ℝ) 1, (f i).u t 0 = W ((f i).wall t))
    (hl : Tendsto (fun i => (f i).width) L (𝓝 0))
    (hx : ∀ᶠ i in L, (f i).wall 1 < x) :
    Tendsto (fun i => (f i).final x) L (𝓝 (W x)) := by
  apply final_limit _ hl hx
  have hM := (abs_nonneg _).trans (hb x)
  refine ⟨M+M+1,by positivity,?_⟩
  intro ε hε
  obtain ⟨η,hη,h⟩ := Metric.continuousAt_iff.mp hc ε hε
  simp only [Real.dist_eq] at h
  have h' (y : ℝ) : |W y - W x| ≤ M+M+1 ∧ (|y-x| < η → |W y - W x| ≤ ε) :=
    ⟨by linarith [abs_sub (W y) (W x),hb x,hb y],fun h₁ => (h h₁).le⟩
  refine ⟨η,hη,?_⟩
  filter_upwards [hi,hw] with i hi hw
  constructor
  · intro z hz
    rw [hi _ hz]
    exact h' _
  · intro t ht
    rw [hw _ ht]
    exact h' _

/-- For a later change, at a point strictly to the right of the final
wall, local convergence of the old data survives if the wall stays away.
Where the old data vanish the wall may pass through the point. -/
theorem restriction
    (hM : 0 < M)
    (hi : ∀ᶠ i in L, ∀ z : ℝ, 0 ≤ z → |(f i).u 0 z| ≤ M)
    (hlocal : ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ ∀ᶠ i in L, ∀ z : ℝ, 0 ≤ z →
      |(f i).wall 0 + (f i).width*z - x| < η → |(f i).u 0 z - v| ≤ ε)
    (hw : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in L, ∀ t ∈ Icc (0:ℝ) 1, |(f i).u t 0| ≤ ε)
    (hd : ∃ d : ℝ, 0 < d ∧ ∀ᶠ i in L, ∀ t ∈ Icc (0:ℝ) 1,
      |(f i).wall t - x| < d → v = 0)
    (hl : Tendsto (fun i => (f i).width) L (𝓝 0))
    (hx : ∀ᶠ i in L, (f i).wall 1 < x) :
    Tendsto (fun i => (f i).final x) L (𝓝 v) := by
  apply final_limit _ hl hx
  refine ⟨M+|v|,by positivity,?_⟩
  intro ε hε
  obtain ⟨η,hη,h⟩ := hlocal ε hε
  obtain ⟨d,hd,h'⟩ := hd
  refine ⟨min η d,lt_min hη hd,?_⟩
  filter_upwards [hi,h,hw M hM,hw ε hε,h'] with i hi h hw₁ hw₂ h'
  constructor
  · exact fun z hz => ⟨(abs_sub _ _).trans (add_le_add (hi z hz) le_rfl),
      fun h₁ => h z hz (lt_min_iff.mp h₁).1⟩
  · intro t ht
    refine ⟨(abs_sub _ _).trans (add_le_add (hw₁ t ht) le_rfl),?_⟩
    intro h₁
    rw [h' t ht (lt_min_iff.mp h₁).2,sub_zero]
    exact hw₂ t ht

/-- An expanding wall leaves newly exposed locations empty in the
short-time limit when the wall data tend to zero. -/
theorem empty_new (hM : 0 < M)
    (hi : ∀ᶠ i in L, ∀ z : ℝ, 0 ≤ z → |(f i).u 0 z| ≤ M)
    (hw : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in L, ∀ t ∈ Icc (0:ℝ) 1, |(f i).u t 0| ≤ ε)
    (hl : Tendsto (fun i => (f i).width) L (𝓝 0))
    {a : ℝ} (ha : x < a) (ha' : ∀ᶠ i in L, a ≤ (f i).wall 0)
    (hx : ∀ᶠ i in L, (f i).wall 1 < x) :
    Tendsto (fun i => (f i).final x) L (𝓝 0) := by
  refine restriction hM hi ?_ hw ⟨1,zero_lt_one,Eventually.of_forall fun _ _ _ _ => rfl⟩ hl hx
  intro ε hε
  refine ⟨a-x,sub_pos.mpr ha,?_⟩
  filter_upwards [ha'] with i ha'
  intro z hz h
  linarith [mul_nonneg (f i).pos.le hz, (abs_lt.mp h).2]


end Change
end SingleControl.Cone
