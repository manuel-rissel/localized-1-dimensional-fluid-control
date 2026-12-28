module

public import Boundary.Pairing

/-!
# Passage from characteristics to the particle estimates

The dynamics are written in displacement time. All arcs are extended even
when they cross the wall. A particle contributes at the end of a cell only
if its path has remained in the open set. The assumptions on the fields
and on the test function are first-derivative and Lipschitz bounds. The
quadratic error, survival decisions and movement of the test at entry are
derived from those bounds. Differentiating the entrance-coordinate pullback
gives the backward equation, including at the endpoints of the interval.
-/

@[expose] public section

variable [spatialPair : LocalizedBoundary.GatePair]

noncomputable section
namespace LocalizedBoundary
open Set Filter MeasureTheory Spatial
open scoped Topology InnerProductSpace

namespace Characteristics

variable {Ω Γ : Set Plane} {c : Chart Ω Γ} {flow : SteadyFlow c}
  {S t d x A L m : ℝ} {z : Plane} {X Y : Plane → Plane} {P : Plane → ℝ}

/-- Directional derivatives along the two prescribed vector fields. -/
def along (u : Plane → ℝ) (V : Plane → Plane) (z : Plane) : ℝ :=
  fderiv ℝ u z (V z)

structure Regular (P : Plane → ℝ) (X Y : Plane → Plane) (L : ℝ) : Prop where
  smooth : Differentiable ℝ P
  first : ∀ z w, |along P X w - along P X z| ≤ L*‖w-z‖
  second : ∀ z w, |along P Y w - along P Y z| ≤ L*‖w-z‖

/-- One path through all remaining pulses after entry at displacement
x. The choice x = 0 describes the particles present at the left endpoint. -/
structure Path (X Y : Plane → Plane) (A d x : ℝ) (z : Plane) where
  u : ℝ → Plane
  v : ℝ → Plane
  w : ℝ → Plane
  start : u 0 = z
  join₁ : v 0 = u (d*(5/4-x))
  join₂ : w 0 = v (d/4)
  inflow : ∀ t ∈ Icc 0 (d*(5/4-x)), HasDerivAt u (X (u t)) t
  reversal : ∀ t ∈ Icc 0 (d/4), HasDerivAt v (-Y (v t)) t
  outflow : ∀ t ∈ Icc 0 (d/4), HasDerivAt w (-X (w t)) t
  bound₁ : ∀ t ∈ Icc 0 (d*(5/4-x)), ‖X (u t)‖ ≤ A
  bound₂ : ∀ t ∈ Icc 0 (d/4), ‖Y (v t)‖ ≤ A
  bound₃ : ∀ t ∈ Icc 0 (d/4), ‖X (w t)‖ ≤ A

namespace Path

variable (γ : Path X Y A d x z)

def finish : Plane := γ.w (d/4)

def stays (P : Plane → ℝ) : Prop := StaysInside P γ.u γ.v γ.w d x

omit spatialPair in
theorem observe (h : Regular P X Y L) :
    ObservedLeg P γ.u X z (d*(5/4-x)) A L (along P X z) ∧
    ObservedLeg P γ.v (-Y) z (d/4) A L (-(along P Y z)) ∧
    ObservedLeg P γ.w (-X) z (d/4) A L (-(along P X z)) := by
  refine ⟨⟨γ.inflow,γ.bound₁,fun _ _ => h.smooth _, fun _ _ => h.first z _⟩,
    ⟨γ.reversal,?_, fun _ _ => h.smooth _, ?_⟩,⟨γ.outflow,?_, fun _ _ => h.smooth _, ?_⟩⟩
  · intro t ht
    simpa using γ.bound₂ t ht
  · intro t _
    simpa only [Pi.neg_apply, map_neg, neg_sub_neg, abs_sub_comm, along] using h.second z (γ.v t)
  · intro t ht
    simpa using γ.bound₃ t ht
  · intro t _
    simpa only [Pi.neg_apply, map_neg, neg_sub_neg, abs_sub_comm, along] using h.first z (γ.w t)

def radius (A : ℝ) := 7/4*A

omit spatialPair in
theorem travel (hd : 0 < d) (hA : 0 ≤ A) (hx : x ∈ Icc (0:ℝ) (5/4)) :
    (∀ s ∈ Icc 0 (d*(5/4-x)), ‖γ.u s-z‖ ≤ radius A*d) ∧
    (∀ s ∈ Icc 0 (d/4), ‖γ.v s-z‖ ≤ radius A*d) ∧
    (∀ s ∈ Icc 0 (d/4), ‖γ.w s-z‖ ≤ radius A*d) := by
  have h : Regular (fun _ => 0) X Y 0 := by
    refine ⟨differentiable_const _, ?_, ?_⟩ <;> intros <;> simp [along]
  obtain ⟨hu,hv,hw⟩ := γ.observe h
  have h0 : ‖γ.u 0-z‖ ≤ A*0 := by simp [γ.start]
  have h1 : ‖γ.v 0-z‖ ≤ A*(0+d*(5/4-x)) := by
    rw [γ.join₁]
    exact hu.travel h0 _ ⟨mul_nonneg hd.le (sub_nonneg.mpr hx.2),le_rfl⟩
  have h2 : ‖γ.w 0-z‖ ≤ A*(0+d*(5/4-x)+d/4) := by
    rw [γ.join₂]
    exact hv.travel h1 _ ⟨by positivity,le_rfl⟩
  have hdx := mul_nonneg hd.le hx.1
  have bound (s : ℝ) (hs : s ≤ 7/4*d) : A*s ≤ radius A*d :=
    (mul_le_mul_of_nonneg_left hs hA).trans_eq (by unfold radius; ring)
  refine ⟨fun s hs => (hu.travel h0 _ hs).trans (bound _ ?_),
    fun s hs => (hv.travel h1 _ hs).trans (bound _ ?_),
    fun s hs => (hw.travel h2 _ hs).trans (bound _ ?_)⟩ <;> linarith [hs.2]

omit spatialPair in
theorem finish_le (hd : 0 < d) (hA : 0 ≤ A) (hx : x ∈ Icc (0:ℝ) (5/4)) :
    ‖γ.finish-z‖ ≤ radius A*d :=
  (γ.travel hd hA hx).2.2 _ ⟨by positivity,le_rfl⟩

omit spatialPair in
theorem interior (hd : 0 < d) (hA : 0 ≤ A) (hx : x ∈ Icc (0:ℝ) (5/4))
    (hL : 0 ≤ L) (hlip : ∀ w, |P w - P z| ≤ L * ‖w-z‖)
    (hm : L * radius A * d < P z) : γ.stays P := by
  have hpos (w : Plane) (hw : ‖w-z‖ ≤ radius A*d) : 0 < P w := by
    have h := (hlip w).trans (mul_le_mul_of_nonneg_left hw hL)
    rw [← mul_assoc] at h
    linarith [(abs_le.mp h).1]
  obtain ⟨h₁,h₂,h₃⟩ := γ.travel hd hA hx
  exact ⟨fun _ hs => hpos _ (h₁ _ (Ioc_subset_Icc_self hs)),
    fun _ hs => hpos _ (h₂ _ hs),fun _ hs => hpos _ (h₃ _ hs)⟩

end Path
open LocalizedBoundary.Characteristics.Path (radius)

/-- Uniform bounds on the extensions of a test and of the signed depth.
The lower speed m is required only near nonzero test values at the inlet. -/
structure Test (c : Chart Ω Γ) (X Y : Plane → Plane) (A L m S : ℝ) where
  p : ℝ → Plane → ℝ
  pt : ℝ → Plane → ℝ
  depth : Plane → ℝ
  speed : 1 ≤ A
  lip : 0 ≤ L
  lower : 0 < m
  region : ∀ z, z ∈ Ω ↔ 0 < depth z
  wall : ∀ y ∈ Ioc (1:ℝ) 2, depth (c.ξ y) = 0
  normal : ∀ y ∈ Ioc (1:ℝ) 2, along depth X (c.ξ y) = inlet c y ∧
    along depth Y (c.ξ y) = GatePair.ratio y * inlet c y
  regular : Regular depth X Y L
  depth_lip : ∀ z w, |depth w-depth z| ≤ L * ‖w-z‖
  p_regular : ∀ t, Regular (p t) X Y (2*L)
  time : ∀ t z, HasDerivAt (fun s => p s z) (pt t z) t
  time_lip : ∀ t s z w, |pt s w-pt t z| ≤ L * (|s-t|+‖w-z‖)
  p_lip : ∀ t s z w, |p s w-p t z| ≤ L * (|s-t|+‖w-z‖)
  bound : ∀ t z, |p t z| ≤ L
  joint : ∀ t ∈ Icc 0 S, ∀ z ∈ Ω, DifferentiableAt ℝ (fun q : ℝ × Plane => p q.1 q.2) (t,z)
  active : ∀ t, ∀ y ∈ Ioc (1:ℝ) 2, p t (c.ξ y) ≠ 0 → m ≤ inlet c y
  collar : ∀ t, ∀ z ∈ Ω, p t z ≠ 0 → depth z < m →
    m ≤ along depth X z ∧ ∃ y ∈ Icc (1:ℝ) 2, along depth Y z = y * along depth X z

namespace Test

variable (u : Test c X Y A L m S)
include u

theorem nonneg : 0 ≤ A := le_trans zero_le_one u.speed

theorem radius_ge : 1 ≤ radius A := by unfold radius; linarith [u.speed]

theorem shift (γ : Path X Y A d 0 z) (hd : 0 < d) (t : ℝ) :
    FrozenLeg d (2*L*radius A) d (u.pt t z) (u.p t γ.finish) (u.p (t+d) γ.finish) := by
  have htravel := γ.finish_le hd u.nonneg ⟨le_rfl, by norm_num⟩
  have der (s : ℝ) :
      HasDerivAt (fun r => u.p (t+r) γ.finish) (u.pt (t+s) γ.finish) s := by
    simpa [Function.comp_def] using
      (u.time (t+s) γ.finish).comp s ((hasDerivAt_id' s).const_add t)
  refine ⟨fun r => u.p (t+r) γ.finish, fun r => u.pt (t+r) γ.finish,
    by simp, rfl, fun s _ => (der s).continuousAt.continuousWithinAt,fun s _ => der s, ?_⟩
  intro s hs
  refine (u.time_lip t (t+s) z γ.finish).trans ?_
  rw [add_sub_cancel_left, abs_of_pos hs.1]
  have htime := hs.2.le.trans (le_mul_of_one_le_left hd.le u.radius_ge)
  exact (mul_le_mul_of_nonneg_left (add_le_add htime htravel) u.lip).trans_eq (by ring)

def small (A L m d : ℝ) : Prop :=
  L * radius A * d < m ∧ 7/4*(L*radius A)*d < m/2

theorem small_eventually : ∀ᶠ n : ℕ in atTop, small A L m (S/n) := by
  have hd := tendsto_natCast_atTop_atTop.const_div_atTop S
  have h₁ : Tendsto (fun n : ℕ => L*radius A*(S/n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hd.const_mul (L*radius A)
  have h₂ : Tendsto (fun n : ℕ => 7/4*(L*radius A)*(S/n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hd.const_mul (7/4*(L*radius A))
  exact (h₁.eventually (gt_mem_nhds u.lower)).and
    (h₂.eventually (gt_mem_nhds (half_pos u.lower)))

/-- Either the initial point is too deep to reach the wall or the test
is supported in the collar of the inlet. In the latter case a full pulse
moves the point strictly farther inside. -/
theorem stays (γ : Path X Y A d 0 z) (hd : 0 < d) (hs : small A L m d)
    (hz : z ∈ Ω) (hp : u.p t z ≠ 0) : γ.stays u.depth := by
  by_cases h : u.depth z < m
  · obtain ⟨hX,y,hy,hY⟩ := u.collar t z hz hp h
    obtain ⟨h₁,h₂,h₃⟩ := γ.observe u.regular
    rw [hY] at h₂
    exact old_particle_stays h₁ h₂ h₃ γ.start γ.join₁ γ.join₂ hd u.nonneg u.lip
      ((u.region z).mp hz) hy (hs.2.trans_le (by linarith))
  · exact γ.interior hd u.nonneg ⟨le_rfl,by norm_num⟩ u.lip (u.depth_lip z)
      (hs.1.trans_le (le_of_not_gt h))

open scoped Classical in
def old (γ : Path X Y A d 0 z) (t : ℝ) : ℝ :=
  if γ.stays u.depth then u.p (t+d) γ.finish else 0

theorem old_difference (γ : Path X Y A d 0 z) (hd : 0 < d) (hs : small A L m d)
    (hb : u.pt t z + (along (u.p t) X z - along (u.p t) Y z / 4) = 0) (hz : z ∈ Ω) :
    |u.old γ t - u.p t z| ≤ 11/4*(2*L*radius A)*d^2 := by
  obtain ⟨h₁,h₂,h₃⟩ := γ.observe (u.p_regular t)
  have hL := u.lip
  have hA := u.nonneg
  by_cases h : γ.stays u.depth
  · rw [old, ite_eq_left h]
    have hleg := ThreeLegs.of_curves h₁ h₂ h₃ γ.start γ.join₁ γ.join₂ hd u.nonneg
      (by positivity) ⟨le_rfl,by norm_num⟩
    exact hleg.test_error (u.shift γ hd t) hb hd (by positivity)
  · have hp : u.p t z = 0 := by
      by_contra h'
      exact h (u.stays γ hd hs hz h')
    rw [old,ite_eq_right h,hp, sub_zero, abs_zero]
    unfold radius
    positivity

/-- The set of displacements whose paths remain in the domain is
determined by those paths, with no depth threshold in its definition. -/
def kept {y : ℝ} (γ : ∀ x : ℝ, Path X Y A d x (c.ξ y)) : Set ℝ :=
  {x ∈ Ioc (0:ℝ) (5/4) | (γ x).stays u.depth}

def newly (a : Plane → ℝ) (t : ℝ) {y : ℝ} (γ : ∀ x : ℝ, Path X Y A d x (c.ξ y))
    (x : ℝ) : ℝ :=
  u.p (t+d) (γ x).finish * (GatePair.f y * inletCurl c y * a (t,x))

def factor (c : Chart Ω Γ) (a : Plane → ℝ) (t y x : ℝ) : ℝ :=
  GatePair.f y * inletCurl c y * a (t,x)

variable {a p : Plane → ℝ} {N y : ℝ}

theorem moved (γ : ∀ x : ℝ, Path X Y A d x (c.ξ y))
    (htr : p (t,y) = u.p t (c.ξ y)) (hd : 0 < d)
    (hw : |factor c a t y x| ≤ N) (hx : x ∈ u.kept γ) :
    |u.newly a t γ x - atEntry c a p t y x| ≤ 2*L*radius A*N*d := by
  have travel := (γ x).finish_le hd u.nonneg (Ioc_subset_Icc_self hx.1)
  have H := u.p_lip t (t+d) (c.ξ y) (γ x).finish
  rw [add_sub_cancel_left, abs_of_pos hd] at H
  have H' : |u.p (t+d) (γ x).finish - u.p t (c.ξ y)| ≤ 2*L*radius A*d :=
    H.trans ((mul_le_mul_of_nonneg_left
      (add_le_add (le_mul_of_one_le_left hd.le u.radius_ge) travel) u.lip).trans_eq (by ring))
  rw [show u.newly a t γ x - atEntry c a p t y x =
      (u.p (t+d) (γ x).finish - u.p t (c.ξ y))*factor c a t y x by
        unfold newly atEntry factor
        rw [htr]
        ring, abs_mul]
  exact (mul_le_mul H' hw (abs_nonneg _) ((abs_nonneg _).trans H')).trans_eq (by ring)

def depthConstant (A L m : ℝ) : ℝ := 7/4*(L*radius A)/m

/-- At an active label the speed is bounded below. Elsewhere the
frozen density is identically zero and no depth expansion is needed. -/
theorem slice (γ : ∀ x : ℝ, Path X Y A d x (c.ξ y))
    (htr : p (t,y) = u.p t (c.ξ y)) (hd : 0 < d) (hs : small A L m d)
    (hy : y ∈ Ioc (1:ℝ) 2)
    (hw : ∀ x, |factor c a t y x| ≤ N) (hkeep : MeasurableSet (u.kept γ))
    (hu : Integrable (atEntry c a p t y)) (hv : Integrable (u.newly a t γ)) :
    RetainedSlice d (depthConstant A L m) (2*L*radius A*N) (L*N)
      (GatePair.cut y) (u.kept γ) (atEntry c a p t y) (u.newly a t γ) := by
  have hM (x : ℝ) : |atEntry c a p t y x| ≤ L*N := by
    rw [show atEntry c a p t y x = u.p t (c.ξ y)*factor c a t y x by
          unfold atEntry factor
          rw [htr]
          ring,abs_mul]
    exact mul_le_mul (u.bound _ _) (hw x) (abs_nonneg _) u.lip
  have hmove := fun x hx => u.moved γ htr hd (hw x) hx
  have hsub : u.kept γ ⊆ Ioc (0:ℝ) (5/4) := fun _ h => h.1
  by_cases h : u.p t (c.ξ y) = 0
  · have hz : atEntry c a p t y = 0 := by funext x; simp [atEntry,htr,h]
    exact RetainedSlice.inactive hkeep hsub hz hv ((abs_nonneg _).trans (hM 0))
      (fun x hx => by simpa [hz] using hmove x hx)
  · have hm := u.active t y hy h
    have hB : 7/4*(L*radius A) ≤ depthConstant A L m * inlet c y := by
      have hA := u.nonneg
      have hL := u.lip
      have hpos := u.lower
      have hnonneg : 0 ≤ depthConstant A L m := by unfold depthConstant radius; positivity
      have hb := mul_le_mul_of_nonneg_left hm hnonneg
      rwa [show depthConstant A L m * m = 7/4*(L*radius A) from
        div_mul_cancel₀ _ u.lower.ne'] at hb
    refine RetainedSlice.of_curves (y := GatePair.ratio y) (P := u.depth) (X := X) (Y := Y) hd u.nonneg u.lip
      (GatePair.ratio_closed (Ioc_subset_Icc_self hy)).1 (u.wall y hy) (hs.1.trans_le hm) hB hkeep hsub hu hv hM hmove ?_
    intro x hx _
    obtain ⟨h₁,h₂,h₃⟩ := (γ x).observe u.regular
    obtain ⟨hx',hy'⟩ := u.normal y hy
    rw [hx'] at h₁ h₃
    rw [hy'] at h₂
    exact ⟨_,_,_,h₁,h₂,h₃,(γ x).start,(γ x).join₁,(γ x).join₂,⟨fun h => h.2,fun h => ⟨hx,h⟩⟩⟩

end Test

/-- Partition at a fixed time into the image R of the surviving initial
particles, and the particles which entered through the wall. The initial
part is measured on its starting set D by area preservation. -/
def ScalarBalance (w₀ w : Vorticity Ω) (M : ℝ) : Prop :=
  ∃ D R : Set Plane, D ⊆ Ω ∧ MeasurableSet R ∧
    (∫ z in R, w z ^ 2 ∂volume.restrict Ω) = (∫ z in D, w₀ z ^ 2) ∧
    ∀ᵐ z ∂volume.restrict Ω, z ∉ R → |w z| ≤ M

def scalarBudget (w₀ : Vorticity Ω) (M : ℝ) : ℝ :=
  ‖w₀‖^2 + (volume.restrict Ω).real univ * M^2

omit spatialPair in
theorem scalar_norm_sq (w : Vorticity Ω) : ‖w‖^2 = ∫ z in Ω, (w z)^2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [Real.inner_apply,sq]

omit spatialPair in
theorem ScalarBalance.energy [IsFiniteMeasure (volume.restrict Ω)]
    {w₀ w : Vorticity Ω} {M : ℝ} (h : ScalarBalance w₀ w M) :
    ‖w‖^2 ≤ scalarBudget w₀ M := by
  obtain ⟨D,R,hD,hR,hvol,hM⟩ := h
  have hi := (Lp.memLp w).integrable_sq
  have hret : (∫ z in R, w z^2 ∂volume.restrict Ω) ≤ ‖w₀‖^2 := by
    rw [hvol, scalar_norm_sq]
    exact setIntegral_mono_set (Lp.memLp w₀).integrable_sq
      (Eventually.of_forall fun z => sq_nonneg _) (Eventually.of_forall fun z => fun hz => hD hz)
  have hin : (∫ z in Rᶜ, w z^2 ∂volume.restrict Ω) ≤ (volume.restrict Ω).real univ*M^2 := by
    rw [← integral_indicator hR.compl]
    have hb : (Rᶜ.indicator (fun z => w z ^ 2)) ≤ᵐ[volume.restrict Ω] (fun _ => M^2) := by
      filter_upwards [hM] with z hz
      by_cases he : z ∈ Rᶜ
      · rw [indicator_of_mem he, ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hz he) _
      · rw [indicator_of_notMem he]
        exact sq_nonneg _
    exact (integral_mono_ae (hi.indicator hR.compl) (integrable_const _) hb).trans_eq
      (by rw [integral_const, smul_eq_mul])
  rw [scalar_norm_sq, ← integral_add_compl hR hi]
  exact add_le_add hret hin

omit spatialPair in
theorem ScalarBalance.mass [IsFiniteMeasure (volume.restrict Ω)]
    {w₀ w : Vorticity Ω} {M : ℝ} (h : ScalarBalance w₀ w M) :
    (∫ z in Ω, |w z|) ≤ (volume.restrict Ω).real univ + scalarBudget w₀ M := by
  have ha : Integrable (fun z => |w z|) (volume.restrict Ω) :=
    ((Lp.memLp w).integrable (by norm_num)).abs
  have h₁ : Integrable (fun _ => (1:ℝ)) (volume.restrict Ω) := integrable_const _
  have hi := (Lp.memLp w).integrable_sq
  refine (integral_mono ha (h₁.add hi) (fun z => ?_)).trans ?_
  · change |w z| ≤ 1 + (w z)^2
    nlinarith [sq_nonneg (|w z|-1),sq_abs (w z)]
  · simp only [Pi.add_apply]
    rw [integral_add h₁ hi,integral_const, smul_eq_mul, mul_one, ← scalar_norm_sq]
    exact add_le_add le_rfl h.energy

/-- A single cell of the transport problem. The decomposition states
conservation of the scalar pairing under the two changes of variables
for surviving old particles and entering new particles. -/
structure Cell (u : Test c X Y A L m S) (a : Plane → ℝ) (d t : ℝ)
    (w w' : Vorticity Ω) where
  prior : ∀ z : Plane, Path X Y A d 0 z
  enter : ∀ y x : ℝ, Path X Y A d x (c.ξ y)
  retained : ∀ y ∈ Ioc (1:ℝ) 2, MeasurableSet (u.kept (enter y))
  measured : AEStronglyMeasurable (fun z => u.old (prior z) t) (volume.restrict Ω)
  slice : ∀ y ∈ Ioc (1:ℝ) 2, Integrable (u.newly a t (enter y))
  incoming : IntervalIntegrable (fun y => ∫ x in u.kept (enter y),
    u.newly a t (enter y) x) volume (1:ℝ) 2
  pairing : (∫ z in Ω, w' z * u.p (t+d) z) =
    (∫ z in Ω, w z * u.old (prior z) t) +
      d * ∫ y in (1:ℝ)..2, ∫ x in u.kept (enter y), u.newly a t (enter y) x

namespace Cell

variable {u : Test c X Y A L m S} {a p : Plane → ℝ} {w w' : Vorticity Ω} {N : ℝ}

theorem increment [IsFiniteMeasure (volume.restrict Ω)]
    (step : Cell u a d t w w') (hΩ : IsOpen Ω) (hd : 0 < d)
    (hs : Test.small A L m d)
    (hb : ∀ z ∈ Ω, u.pt t z + (along (u.p t) X z - along (u.p t) Y z / 4) = 0)
    (hmass : (∫ z in Ω, |w z|) ≤ N) :
    |((∫ z in Ω, w' z * u.p (t+d) z) - (∫ z in Ω, w z * u.p t z)) -
      d * ∫ y in (1:ℝ)..2, ∫ x in u.kept (step.enter y), u.newly a t (step.enter y) x|
        ≤ N * (11/4*(2*L*radius A))*d^2 := by
  have hA := u.nonneg
  have hL := u.lip
  have hw := (Lp.memLp w).integrable (by norm_num)
  have hp : Integrable (fun z => w z*u.p t z) (volume.restrict Ω) :=
    hw.mul_bdd (u.p_regular t).smooth.continuous.aestronglyMeasurable
      (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact u.bound _ _)
  have hq : Integrable (fun z => w z*u.old (step.prior z) t) (volume.restrict Ω) := by
    apply hw.mul_bdd (c := L) step.measured
    filter_upwards with z
    rw [Real.norm_eq_abs,Test.old]
    split
    · exact u.bound _ _
    · simpa
  rw [step.pairing,add_sub_right_comm,add_sub_cancel_right, ← integral_sub hq hp]
  simp_rw [← mul_sub]
  refine old_particle_error hw hmass (by unfold radius; positivity) ?_
  filter_upwards [ae_restrict_mem hΩ.measurableSet] with z hz
  exact u.old_difference _ hd hs (hb z hz) hz

theorem estimate [IsFiniteMeasure (volume.restrict Ω)]
    (step : Cell u a d t w w') (hΩ : IsOpen Ω) (hd : 0 < d)
    (hs : Test.small A L m d)
    (hb : ∀ z ∈ Ω, u.pt t z + (along (u.p t) X z - along (u.p t) Y z / 4) = 0)
    {W : ℝ} (hmass : (∫ z in Ω, |w z|) ≤ W)
    (htr : ∀ y ∈ Ioc (1:ℝ) 2, p (t,y) = u.p t (c.ξ y))
    (hN : 0 ≤ N) (hw : ∀ y ∈ Ioc (1:ℝ) 2, ∀ x, |Test.factor c a t y x| ≤ N)
    (hu : ∀ y ∈ Ioc (1:ℝ) 2, Integrable (atEntry c a p t y))
    (hi : IntervalIntegrable (fun y => ∫ x in (0:ℝ)..GatePair.cut y,
      atEntry c a p t y x) volume (1:ℝ) 2) :
    ParticleCell c a p d t (W*(11/4*(2*L*radius A))) (Test.depthConstant A L m)
      (2*L*radius A*N) (L*N)
      ((∫ z in Ω, w' z * u.p (t+d) z) - (∫ z in Ω, w z * u.p t z)) := by
  have hA := u.nonneg
  have hL := u.lip
  have hm := u.lower
  exact ⟨by unfold Test.depthConstant radius; positivity,by unfold radius; positivity,
    fun y => u.kept (step.enter y),fun y => u.newly a t (step.enter y),
    fun y hy => u.slice _ (htr y hy) hd hs hy (hw y hy) (step.retained y hy)
      (hu y hy) (step.slice y hy),step.incoming,hi,step.increment hΩ hd hs hb hmass⟩

end Cell

variable {a p : Plane → ℝ}

/-- The inlet mass times the incoming vorticity is bounded, since
both the signal and the unscaled arclength profile are bounded. -/
theorem factor_bound (c : Chart Ω Γ) (ha : Continuous a)
    (hs : tsupport a ⊆ Ioo 0 S ×ˢ Ioo (1/2) (3/4)) :
    ∃ N : ℝ, 0 ≤ N ∧ ∀ t y x, |Test.factor c a t y x| ≤ N := by
  have hc : HasCompactSupport a :=
    (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset (isClosed_tsupport a)
      (hs.trans (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self))
  obtain ⟨M,hM⟩ := hc.exists_bound_of_continuous ha
  obtain ⟨F,hF⟩ := GatePair.f_compact.exists_bound_of_continuous GatePair.f_smooth.continuous
  have hm := (norm_nonneg _).trans (hM (0,0))
  have hf := (norm_nonneg _).trans (hF 0)
  have hl := c.L_pos
  obtain ⟨G,hG⟩ := GatePair.trace_compact.exists_bound_of_continuous GatePair.trace_smooth.continuous
  have hg := (norm_nonneg _).trans (hG 0)
  refine ⟨F*(G/c.L)*M,by positivity,?_⟩
  intro t y x
  have hfy : |GatePair.f y| ≤ F := by simpa using hF y
  have hgy : |GatePair.trace y| ≤ G := by simpa using hG y
  rw [Test.factor,inletCurl,abs_mul,abs_mul, abs_div,abs_of_pos hl]
  exact mul_le_mul (mul_le_mul hfy (div_le_div_of_nonneg_right hgy hl.le) (by positivity) hf)
    (by simpa using hM (t,x)) (abs_nonneg _) (by positivity)

theorem frozen_integrable (c : Chart Ω Γ) (ha : Continuous a)
    (hs : tsupport a ⊆ Ioo 0 S ×ˢ Ioo (1/2) (3/4)) (p : Plane → ℝ) (t y : ℝ) :
    Integrable (atEntry c a p t y) := by
  have hsup : HasCompactSupport (fun x => a (t,x)) := by
    apply HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a := (1:ℝ)/2) (b := 3/4))
    intro x hx
    exact Ioo_subset_Icc_self (hs (subset_tsupport a (show (t,x) ∈ Function.support a from hx))).2
  have hh : Continuous (fun x => a (t,x)) :=
    ha.comp (continuous_const.prodMk continuous_id)
  exact (hh.integrable_of_hasCompactSupport hsup).const_mul _

theorem frozen_interval (c : Chart Ω Γ) (ha : Continuous a) (hp : Continuous p) (t : ℝ) :
    IntervalIntegrable (fun y => ∫ x in (0:ℝ)..GatePair.cut y,
      atEntry c a p t y x) volume (1:ℝ) 2 := by
  have hh : Continuous (fun x => a (t,x)) :=
    ha.comp (continuous_const.prodMk continuous_id)
  have hu : Continuous (fun r => ∫ x in (0:ℝ)..r, a (t,x)) :=
    continuous_iff_continuousAt.mpr fun r =>
      (intervalIntegral.integral_hasDerivAt_right (hh.intervalIntegrable 0 r)
        hh.aestronglyMeasurable.stronglyMeasurableAtFilter hh.continuousAt).continuousAt
  have hq : Continuous (fun y => p (t,y)) :=
    hp.comp (continuous_const.prodMk continuous_id)
  have hr := GatePair.cut_continuous
  simp only [atEntry, intervalIntegral.integral_const_mul]
  exact (((hq.mul GatePair.f_smooth.continuous).mul (inletCurl_smooth c).continuous).mul
    (hu.comp hr)).intervalIntegrable _ _

/-- The pullback formula on the entrance strip determines both end
values, and by continuity it also determines the test on the open inlet. -/
structure Coordinates (flow : SteadyFlow c) (S : ℝ) : Prop where
  opened : IsOpen Ω
  compact : IsCompact (closure Ω)
  nonempty : Ω.Nonempty
  reach : ∀ r ∈ flow.region, r.1 < S
  positive : 0 < S

variable {φ : TestSpace Ω} {u : Test c X Y A L m S}

def Pullback (flow : SteadyFlow c) (φ : TestSpace Ω) (u : Test c X Y A L m S) : Prop :=
  ∀ t ∈ Icc 0 S, ∀ r ∈ flow.region,
    u.p t (Transit.entrance flow.Φ c.ξ r) = adjointTrace flow S φ (t-r.1,r.2)

/-- Differentiate the pullback along the steady characteristic through z.
The two translations of the time coordinate cancel. Restricting to the
closed time interval also gives the identity at its endpoints. -/
theorem Pullback.backward (hp : Pullback flow φ u) (h : Coordinates flow S)
    (hZ : ∀ z ∈ Ω, flow.Z z = X z - (1/4:ℝ) • Y z)
    (ht : t ∈ Icc 0 S) (z : Plane) (hz : z ∈ Ω) :
    u.pt t z + (along (u.p t) X z - along (u.p t) Y z / 4) = 0 := by
  let g (s : ℝ) := flow.Φ (s-t) z
  have hg₀ : g t = z := by simp [g,flow.identity]
  have hg : HasDerivAt g (flow.Z z) t := by
    simpa only [Function.comp_def,sub_self,flow.identity,one_smul,g] using
      (flow.integral_curve z (t-t)).scomp (h := fun s => s-t) t ((hasDerivAt_id' t).sub_const t)
  let P (q : ℝ × Plane) := u.p q.1 q.2
  let D := fderiv ℝ P (t,z)
  have hd : HasFDerivAt P D (t,z) := (u.joint t ht z hz).hasFDerivAt
  have hd' : HasFDerivAt P D (t,g t) := by rwa [hg₀]
  have hs : HasFDerivAt (u.p t) (fderiv ℝ (u.p t) z) (g t) := by
    rw [hg₀]
    exact ((u.p_regular t).smooth z).hasFDerivAt
  have h₁ : D (1,0) = u.pt t z :=
    (hd.comp_hasDerivAt (f := fun s => (s,z)) t
      ((hasDerivAt_id' t).prodMk (hasDerivAt_const t z))).unique (u.time t z)
  have h₂ : D (0,flow.Z z) = fderiv ℝ (u.p t) z (flow.Z z) :=
    (hd'.comp_hasDerivAt (f := fun s => (t,g s)) t
      ((hasDerivAt_const t t).prodMk hg)).unique (hs.comp_hasDerivAt t hg)
  have h₃ : HasDerivAt (fun s => u.p s (g s)) (D (1,flow.Z z)) t :=
    hd'.comp_hasDerivAt (f := fun s => (s,g s)) t ((hasDerivAt_id' t).prodMk hg)
  obtain ⟨ho,hbij,_⟩ := flow.coordinates h.opened h.compact h.nonempty
  obtain ⟨r,hr,he⟩ := hbij.surjOn hz
  have hc : Continuous (fun s : ℝ => (s-t+r.1,r.2)) :=
    ((continuous_id.sub continuous_const).add continuous_const).prodMk continuous_const
  have hin : ∀ᶠ s : ℝ in 𝓝 t, (s-t+r.1,r.2) ∈ flow.region :=
    hc.continuousAt.eventually (ho.mem_nhds (by simpa using hr))
  have heq : (fun s => u.p s (g s)) =ᶠ[𝓝[Icc 0 S] t] (fun _ => u.p t z) := by
    filter_upwards [self_mem_nhdsWithin,hin.filter_mono nhdsWithin_le_nhds] with s hs hmem
    have hm : g s = Transit.entrance flow.Φ c.ξ (s-t+r.1,r.2) := by
      simp only [g,← he,Transit.entrance,flow.group]
    rw [hm,hp s hs _ hmem,← he,hp t ht r hr]
    simp only [show s-(s-t+r.1) = t-r.1 by ring]
  have hc₀ : HasDerivWithinAt (fun s => u.p s (g s)) 0 (Icc 0 S) t :=
    (hasDerivAt_const t (u.p t z)).hasDerivWithinAt.congr_of_eventuallyEq_of_mem heq ht
  have hu := uniqueDiffOn_Icc h.positive t ht
  have he₀ := (h₃.hasDerivWithinAt.derivWithin hu).symm.trans (hc₀.derivWithin hu)
  rw [show ((1:ℝ),flow.Z z) = (1,0) + (0,flow.Z z) by simp, map_add,h₁,h₂,
    hZ _ hz,map_sub,map_smul,smul_eq_mul] at he₀
  unfold along
  linarith

theorem Coordinates.trace_continuous (h : Coordinates flow S) (φ : TestSpace Ω) :
    Continuous (adjointTrace flow S φ) := by
  obtain ⟨ho,hbij,_⟩ := flow.coordinates h.opened h.compact h.nonempty
  obtain ⟨hw,hc,hs,_⟩ := representative_spec h.opened φ
  exact (Transit.smooth_inflow ho hbij flow.smooth flow.nonsingular h.reach hw hc hs).1.continuous

theorem Pullback.initial (hp : Pullback flow φ u) (h : Coordinates flow S)
    (hz : z ∈ Ω) : u.p 0 z = 0 := by
  obtain ⟨_,hbij,_⟩ := flow.coordinates h.opened h.compact h.nonempty
  obtain ⟨r,hr,rfl⟩ := hbij.surjOn hz
  rw [hp 0 ⟨le_rfl,h.positive.le⟩ r hr]
  have hout : Transit.reverseTime S (0-r.1,r.2) ∉ flow.region := by
    intro hi
    have ht := h.reach _ hi
    change S-(0-r.1) < S at ht
    linarith [hr.1]
  exact indicator_of_notMem hout _

theorem Pullback.final (hp : Pullback flow φ u) (h : Coordinates flow S)
    (hz : z ∈ Ω) : u.p S z = representative Ω φ z := by
  obtain ⟨_,hbij,_⟩ := flow.coordinates h.opened h.compact h.nonempty
  obtain ⟨r,hr,rfl⟩ := hbij.surjOn hz
  rw [hp S ⟨h.positive.le,le_rfl⟩ r hr]
  have he : Transit.reverseTime S (S-r.1,r.2) = r := Transit.reverseTime_reverseTime S r
  simp only [adjointTrace,Transit.inflow,Function.comp_apply,he,indicator_of_mem hr]

theorem Pullback.trace (hp : Pullback flow φ u) (h : Coordinates flow S)
    (ht : t ∈ Icc 0 S) {y : ℝ} (hy : y ∈ Ioc (1:ℝ) 2) :
    adjointTrace flow S φ (t,y) = u.p t (c.ξ y) := by
  rcases hy.2.eq_or_lt with hy'|hy'
  · subst y
    have hz : u.p t (c.ξ 2) = 0 := by
      by_contra he
      have hm := u.active t _ hy he
      rw [inlet, GatePair.f_off _ (by simp),zero_div] at hm
      exact (not_le_of_gt u.lower) hm
    have hout : Transit.reverseTime S (t,2) ∉ flow.region :=
      fun hi => lt_irrefl _ hi.2.1.2
    rw [hz]
    exact indicator_of_notMem hout _
  have hy₀ : y ∈ Ioo (1:ℝ) 2 := ⟨hy.1,hy'⟩
  have hr : Tendsto (fun r : ℝ => (r,y)) (𝓝[>] 0) (𝓝 (0,y)) :=
    tendsto_nhdsWithin_of_tendsto_nhds
      (continuous_id.prodMk continuous_const).continuousAt.tendsto
  have hin : ∀ᶠ r : ℝ in 𝓝[>] 0, (r,y) ∈ flow.region := by
    have hin₀ : ∀ᶠ r : ℝ in 𝓝 0, 0 < r → Transit.entrance flow.Φ c.ξ (r,y) ∈ Ω :=
      (continuous_id.prodMk (continuous_const (y:=y))).continuousAt.tendsto.eventually (flow.inward y hy₀)
    obtain ⟨δ,hδ,hs⟩ := Metric.eventually_nhds_iff.mp hin₀
    filter_upwards [Ioo_mem_nhdsGT hδ] with r hr'
    exact ⟨hr'.1,hy₀,fun a ha =>
      hs (by simpa [Real.dist_eq, abs_of_pos ha.1] using (ha.2.trans_lt hr'.2)) ha.1⟩
  have ht₁ : Tendsto (fun r : ℝ => adjointTrace flow S φ (t-r,y)) (𝓝[>] 0)
      (𝓝 (adjointTrace flow S φ (t,y))) := by
    have hcont : Continuous (fun r : ℝ => adjointTrace flow S φ (t-r,y)) :=
      (h.trace_continuous φ).comp
        ((continuous_const.sub continuous_id).prodMk continuous_const)
    simpa only [sub_zero] using (hcont.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto
  have ht₂ : Tendsto (fun r : ℝ => u.p t (Transit.entrance flow.Φ c.ξ (r,y)))
      (𝓝[>] 0) (𝓝 (u.p t (c.ξ y))) := by
    have he := (u.p_regular t).smooth.continuous.continuousAt.tendsto.comp
      ((flow.regular (0,y) hy₀).tendsto.comp hr)
    simpa only [Function.comp_def,Transit.entrance,flow.identity] using he
  exact tendsto_nhds_unique ht₁ (ht₂.congr' (hin.mono (fun r hmem => hp t ht _ hmem)))

end Characteristics

open Characteristics
open LocalizedBoundary.Characteristics.Path (radius)

variable {Ω Γ : Set Plane} {c : Chart Ω Γ} {flow : SteadyFlow c}
  {S : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {a : E →ᵃ[ℝ] (Plane → ℝ)} {Y : ℕ → E →ᵃ[ℝ] Vorticity Ω}

/-- Sufficient data from the characteristic construction. The state at
each grid point is a scalar L² class. The same sequence is used for all
test functions. ScalarBalance describes the partition by origin and Cell
describes the one-step change of variables with its actual path integrals.
There is no assumed bound on a terminal pairing or on its local error. -/
def CellData (flow : SteadyFlow c) (S : ℝ) (a : E →ᵃ[ℝ] (Plane → ℝ))
    (Y : ℕ → E →ᵃ[ℝ] Vorticity Ω) : Prop :=
  ∃ (X₁ X₂ : Plane → Plane) (w₀ : Vorticity Ω),
    (∀ z ∈ Ω, flow.Z z = X₁ z - (1/4:ℝ) • X₂ z) ∧
    ∀ q : E, ∃ (w : ℕ → ℕ → Vorticity Ω) (M : ℝ),
      (∀ n : ℕ, 0 < n → w n 0 = w₀ ∧ w n n = Y n q ∧
        ∀ j ≤ n, ScalarBalance w₀ (w n j) M) ∧
      ∀ φ : TestSpace Ω, ∃ (A L m : ℝ) (u : Test c X₁ X₂ A L m S),
        Pullback flow φ u ∧ ∀ᶠ n : ℕ in atTop, ∀ j < n,
          Nonempty (Cell u (a q) (S/n) (j*(S/n)) (w n j) (w n (j+1)))

def CharacteristicData (flow : SteadyFlow c) (S : ℝ) (a : E →ᵃ[ℝ] (Plane → ℝ))
    (Y : ℕ → E →ᵃ[ℝ] Vorticity Ω) : Prop :=
  Coordinates flow S ∧
  (∀ q : E, Continuous (a q) ∧ tsupport (a q) ⊆ Ioo 0 S ×ˢ Ioo (1/2) (3/4)) ∧
  CellData flow S a Y

theorem CharacteristicData.estimates (data : CharacteristicData flow S a Y) :
    ParticleEstimates flow S a Y := by
  obtain ⟨hd,ha,X₁,X₂,w₀,hZ,families⟩ := data
  have : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.mpr ((measure_mono subset_closure).trans_lt
      hd.compact.measure_lt_top).ne
  intro q
  obtain ⟨w,M,hw,hu⟩ := families q
  refine ⟨⟨max ‖Y 0 q‖ (Real.sqrt (scalarBudget w₀ M)),?_⟩,?_⟩
  · intro n
    rcases Nat.eq_zero_or_pos n with rfl|hn
    · exact le_max_left _ _
    · rw [← (hw n hn).2.1]
      exact (Real.le_sqrt_of_sq_le ((hw n hn).2.2 n le_rfl).energy).trans (le_max_right _ _)
  intro φ
  obtain ⟨A,L,m,u,hp,hcells⟩ := hu φ
  obtain ⟨ha',hs⟩ := ha q
  obtain ⟨N,hN,hweight⟩ := factor_bound c ha' hs
  let B (n j : ℕ) := ∫ z in Ω, (w n j z)*u.p (j*(S/n)) z
  refine ⟨B,((volume.restrict Ω).real univ + scalarBudget w₀ M)*(11/4*(2*L*radius A)),
    Test.depthConstant A L m,2*L*radius A*N,L*N,?_,?_,?_⟩
  · apply Eventually.of_forall
    intro n
    simp only [B,Nat.cast_zero,zero_mul]
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem hd.opened.measurableSet] with z hz
    rw [hp.initial hd hz,mul_zero,Pi.zero_apply]
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
    unfold B
    rw [mul_div_cancel₀ _ hn'.ne', (hw n hn).2.1,testFunctional,
      InnerProductSpace.toDual_apply_apply,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hd.opened.measurableSet,
      (representative_represents φ).2.2.2] with z hz he
    rw [hp.final hd hz,he,Real.inner_apply,mul_comm]
  · filter_upwards [eventually_gt_atTop 0,hcells,u.small_eventually] with n hn hc hsmall
    intro j hj
    have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
    have hd' : 0 < S/n := div_pos hd.positive hn'
    have ht : j*(S/n) ∈ Icc (0:ℝ) S := by
      refine ⟨by positivity, ?_⟩
      exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj.le) hd'.le).trans_eq
        (mul_div_cancel₀ S hn'.ne')
    obtain ⟨step⟩ := hc j hj
    simp only [B,Nat.cast_add,Nat.cast_one, add_mul, one_mul]
    rw [← add_mul]
    exact step.estimate hd.opened hd' hsmall (hp.backward hd hZ ht)
      ((hw n hn).2.2 j hj.le).mass
      (fun _ hy => hp.trace hd ht hy) hN (fun y _ => hweight _ y)
      (fun y _ => frozen_integrable c ha' hs _ _ y)
      (frozen_interval c ha' (hd.trace_continuous φ) _)

end LocalizedBoundary
