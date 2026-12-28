module
public import Boundary.Switched

/-!
# Reversible flows and the particle partition

All the stages are obtained from the same two autonomous flows. To test
survival, project the closed set of points and times where a trajectory is
outside. This projection is σ-compact. To separate the two populations,
reverse the last two legs and stop at the later of two putative entries.
One trajectory would then be in the open domain and on the wall at once.
-/

@[expose] public section

variable [spatialPair : LocalizedBoundary.GatePair]

noncomputable section
namespace LocalizedBoundary
open Set Filter MeasureTheory Spatial Characteristics

namespace Switched
variable {Ω Γ : Set Plane} {c : Chart Ω Γ} {X Y : Plane → Plane} {A d L m S : ℝ}

omit spatialPair in
/-- Closed sets of space-time points have Borel projections here because
the ambient space is σ-compact. -/
theorem exits {U : Set (ℝ × Plane)} (h : IsClosed U) :
    MeasurableSet (Prod.snd '' U) := by
  obtain ⟨K,hK,he⟩ := (isSigmaCompact_univ.of_isClosed_subset h (subset_univ _)).image
    continuous_snd
  rw [← he]
  exact MeasurableSet.iUnion fun n => (hK n).measurableSet

omit spatialPair in
theorem safe_times (hΩ : IsOpen Ω) {T : Plane → ℝ} (hT : Continuous T)
    {Z : ℝ × Plane → Plane} (hZ : Continuous Z) {b : ℝ → ℝ} (hb : Continuous b) :
    MeasurableSet {z : Plane | ∀ s, b s ≤ T z → Z (b s,z) ∈ Ω} := by
  have ht : IsClosed {p : ℝ × Plane | b p.1 ≤ T p.2} :=
    isClosed_le (hb.comp continuous_fst) (hT.comp continuous_snd)
  have hz : IsClosed {p : ℝ × Plane | Z (b p.1,p.2) ∉ Ω} :=
    hΩ.isClosed_compl.preimage (hZ.comp ((hb.comp continuous_fst).prodMk continuous_snd))
  convert (exits (ht.inter hz)).compl using 1
  ext z
  simp [Set.mem_image, Prod.exists]

omit spatialPair in
theorem safe_open (hΩ : IsOpen Ω) {T : Plane → ℝ} (hT : Continuous T)
    {Z : ℝ × Plane → Plane} (hZ : Continuous Z) :
    MeasurableSet {z : Plane | ∀ s ∈ Ioc 0 (T z), Z (s,z) ∈ Ω} := by
  convert safe_times hΩ hT hZ Real.continuous_exp using 1
  ext z
  constructor
  · exact fun h s hs => h _ ⟨Real.exp_pos _,hs⟩
  intro h s hs
  simpa only [Real.exp_log hs.1] using h (Real.log s) (by rw [Real.exp_log hs.1]; exact hs.2)

omit spatialPair in
theorem safe_closed (hΩ : IsOpen Ω) {T : Plane → ℝ} (hT : Continuous T)
    {Z : ℝ × Plane → Plane} (hZ : Continuous Z) :
    MeasurableSet {z : Plane | ∀ s ∈ Icc 0 (T z), Z (s,z) ∈ Ω} := by
  convert safe_times hΩ hT hZ (continuous_id' (X := ℝ)).abs using 1
  ext z
  constructor
  · exact fun h s hs => h _ ⟨abs_nonneg _,hs⟩
  intro h s hs
  simpa only [abs_of_nonneg hs.1] using h s (by simpa [abs_of_nonneg hs.1] using hs.2)

structure Motion (X : Plane → Plane) (A : ℝ) where
  move : ℝ → Plane ≃ᵐ Plane
  identity : ∀ z, move 0 z = z
  add : ∀ s t z, move (s+t) z = move s (move t z)
  area : ∀ s, MeasurePreserving (move s)
  regular : Continuous (fun p : ℝ × Plane => move p.1 p.2)
  curve : ∀ z s, HasDerivAt (fun t => move t z) (X (move s z)) s
  bounded : ∀ z, ‖X z‖ ≤ A

omit spatialPair in
theorem Motion.reverse (α : Motion X A) (z : Plane) (s : ℝ) :
    HasDerivAt (fun t => α.move (-t) z) (-X (α.move (-s) z)) s := by
  simpa [Function.comp_def] using (α.curve z (-s)).scomp (h := fun t => -t) s (hasDerivAt_id' s).neg

structure Pair (X Y : Plane → Plane) (A : ℝ) where
  α : Motion X A
  β : Motion Y A

namespace Pair
variable (p : Pair X Y A)

def path (d x : ℝ) (z : Plane) : Path X Y A d x z :=
  let u := fun t => p.α.move t z
  let v := fun t => p.β.move (-t) (u (d*(5/4-x)))
  let w := fun t => p.α.move (-t) (v (d/4))
  ⟨u,v,w,p.α.identity _,by simp [v,p.β.identity],by simp [w,p.α.identity],
    fun _ _ => p.α.curve _ _,fun _ _ => p.β.reverse _ _, fun _ _ => p.α.reverse _ _,
    fun _ _ => p.α.bounded _,fun _ _ => p.β.bounded _,fun _ _ => p.α.bounded _⟩

def F (d : ℝ) : Plane ≃ᵐ Plane :=
  ((p.α.move (d*(5/4-0))).trans (p.β.move (-(d/4)))).trans (p.α.move (-(d/4)))

omit spatialPair in
theorem area (d : ℝ) : MeasurePreserving (p.F d) :=
  (p.α.area _).comp ((p.β.area _).comp (p.α.area _))

def safe (Ω : Set Plane) (d x : ℝ) (z : Plane) : Prop :=
  (∀ t ∈ Ioc 0 (d*(5/4-x)), (p.path d x z).u t ∈ Ω) ∧
  (∀ t ∈ Icc 0 (d/4), (p.path d x z).v t ∈ Ω) ∧
  (∀ t ∈ Icc 0 (d/4), (p.path d x z).w t ∈ Ω)

theorem safe_iff (u : Test c X Y A L m S) (d x : ℝ) (z : Plane) :
    p.safe Ω d x z ↔ (p.path d x z).stays u.depth := by
  simp only [safe,Path.stays,StaysInside,u.region]

omit spatialPair in
theorem safe_meas (hΩ : IsOpen Ω) (d : ℝ)
    {x : Plane → ℝ} (hx : Continuous x) {z : Plane → Plane} (hz : Continuous z) :
    MeasurableSet {l | p.safe Ω d (x l) (z l)} := by
  have ht : Continuous (fun l => d*(5/4-x l)) :=
    continuous_const.mul (continuous_const.sub hx)
  have hu : Continuous (fun q : ℝ × Plane => (p.path d (x q.2) (z q.2)).u q.1) :=
    p.α.regular.comp (continuous_fst.prodMk (hz.comp continuous_snd))
  have hu₀ := p.α.regular.comp (ht.prodMk hz)
  have hv : Continuous (fun q : ℝ × Plane => (p.path d (x q.2) (z q.2)).v q.1) :=
    p.β.regular.comp (continuous_fst.neg.prodMk (hu₀.comp continuous_snd))
  have hv₀ := p.β.regular.comp ((continuous_const (y:=-(d/4))).prodMk hu₀)
  have hw : Continuous (fun q : ℝ × Plane => (p.path d (x q.2) (z q.2)).w q.1) :=
    p.α.regular.comp (continuous_fst.neg.prodMk (hv₀.comp continuous_snd))
  exact (safe_open hΩ ht hu).inter ((safe_closed hΩ (continuous_const (y:=d/4)) hv).inter
    (safe_closed hΩ (continuous_const (y:=d/4)) hw))

/-- Extend the wall coordinate outside its working interval. -/
def wall (c : Chart Ω Γ) (y : ℝ) : Plane := c.ξ (max (1/2) (min 3 y))

omit spatialPair in
theorem wall_eq (c : Chart Ω Γ) (y : ℝ) (hy : y ∈ Ioc (1:ℝ) 2) :
    wall c y = c.ξ y := by
  rcases hy with ⟨h₁,h₂⟩
  rw [wall, min_eq_right (by linarith),max_eq_right (by linarith)]

omit spatialPair in
theorem wall_cont (c : Chart Ω Γ) : Continuous (wall c) := by
  apply c.smooth.continuousOn.comp_continuous
    (continuous_const.max (continuous_const.min continuous_id))
  intro y
  change max (1/2:ℝ) (min 3 y) ∈ Ioo (0:ℝ) 5
  exact ⟨lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) (le_max_left _ _),
    max_lt (by norm_num) ((min_le_left _ _).trans_lt (by norm_num))⟩

def sectionSet (c : Chart Ω Γ) (d y : ℝ) :=
  {x ∈ Ioc (0:ℝ) (5/4) | p.safe Ω d x (wall c y)}

def landing (c : Chart Ω Γ) (d : ℝ) (q : Plane) :=
  (p.path d q.2 (wall c q.1)).finish

omit spatialPair in
theorem landing_cont (c : Chart Ω Γ) (d : ℝ) : Continuous (p.landing c d) := by
  have ht : Continuous (fun q : Plane => d*(5/4-q.2)) :=
    continuous_const.mul (continuous_const.sub continuous_snd)
  have hu := p.α.regular.comp (ht.prodMk ((wall_cont c).comp continuous_fst))
  have hv := p.β.regular.comp ((continuous_const (y:=-(d/4))).prodMk hu)
  exact p.α.regular.comp ((continuous_const (y:=-(d/4))).prodMk hv)

omit spatialPair in
theorem labels_meas (hΩ : IsOpen Ω) (c : Chart Ω Γ) (d : ℝ) :
    MeasurableSet (labels (p.sectionSet c d)) :=
  (measurable_fst measurableSet_Ioc).inter ((measurable_snd measurableSet_Ioc).inter
    (p.safe_meas hΩ d continuous_snd ((wall_cont c).comp continuous_fst)))


def Jacobian (c : Chart Ω Γ) (d : ℝ) : Prop :=
  ∀ q ∈ labels (p.sectionSet c d), DifferentiableAt ℝ (p.landing c d) q ∧
    |(fderiv ℝ (p.landing c d) q).det| = d * GatePair.f q.1
