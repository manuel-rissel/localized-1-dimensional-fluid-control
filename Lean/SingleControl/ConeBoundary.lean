module
public import SingleControl.ConeExact
public import SingleControl.PulseParameter
public import SingleControl.PulseEntropy
public import SingleControl.PulseUnique

/-! # Pulse generators and the exact boundary cone -/

@[expose] public noncomputable section
namespace SingleControl.Cone
open Set MeasureTheory Filter SingleControl.Pulse
open scoped Topology ENNReal unitInterval
set_option maxHeartbeats 720000


variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {q w : α → ℝ}
  {R : ℝ} {Φ : ℝ → I}

/-- The cone contains a representative of w · f(q). -/
def Trace (C : ClosedCone (Lp ℝ 2 μ)) (q w : α → ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ u ∈ C.carrier, ⇑u =ᵐ[μ] fun x => w x * f (q x)

theorem trace_iff {C : ClosedCone (Lp ℝ 2 μ)} (hw : Measurable w) (hq : Measurable q)
    {f : ℝ → ℝ} (hf : Measurable f) :
    Trace C q w f ↔ Contains (C.preimage (pull μ hw hq).toContinuousLinearMap) f := by
  constructor
  · rintro ⟨u,hu,he⟩
    have hm := (memLp_weighted hw hq hf).mp (MemLp.ae_eq he (Lp.memLp u))
    have hp : pull μ hw hq (hm.toLp f) = u :=
      Lp.ext ((pull_congr hw hq hm.coeFn_toLp).trans he.symm)
    refine ⟨hm.toLp f,?_,hm.coeFn_toLp⟩
    change pull μ hw hq (hm.toLp f) ∈ C.carrier
    rwa [hp]
  · rintro ⟨u,hu,he⟩
    exact ⟨pull μ hw hq u,hu,pull_congr hw hq he⟩

/-- A generator uses one admissible pulse, one positive amplitude and
a family of classical half-line cells, one for each drift parameter. -/
def generators (μ : Measure α) (q w : α → ℝ) : Set (Lp ℝ 2 μ) :=
  {u | ∃ A : ℝ, 0 < A ∧ ∃ b : ℝ → ℝ, Shape b ∧ ∃ c : ∀ r, Cell b r,
    ⇑u =ᵐ[μ] fun x => A * w x * (c (A * q x)).moment}

def boundary (μ : Measure α) (q w : α → ℝ) : ClosedCone (Lp ℝ 2 μ) :=
  ClosedCone.generated (generators μ q w)

/-- The non-strict sign includes the identically zero pulse. -/
theorem moment_nonpos {b : ℝ → ℝ} (hb : Shape b) {r : ℝ} (c : Cell b r) :
    r * c.moment ≤ 0 := by
  by_cases hr : r = 0
  · subst r
    rw [zero_mul]
  have hc : 0 ≤ ∫ z in Ioi (0:ℝ), c.cost z := integral_nonneg c.cost_nonneg
  simpa only [(c.entropy hb).2,Cell.factor,hr,ite_false,neg_nonneg] using hc

theorem generators_signed (hw : Measurable w) (hq : Measurable q) :
    generators μ q w ⊆ (pull μ hw hq) '' (signed (weighted μ q w)).carrier := by
  rintro u ⟨A,_,b,hb,c,he⟩
  let f : ℝ → ℝ := fun r => A * (c (A*r)).moment
  have hf : Continuous f :=
    continuous_const.mul ((Cell.moment_continuous c hb).comp (continuous_const.mul continuous_id))
  have he' : ⇑u =ᵐ[μ] fun x => w x * f (q x) := by
    filter_upwards [he] with x hx
    rw [hx]
    unfold f
    ring
  have hm := (memLp_weighted hw hq hf.measurable).mp (MemLp.ae_eq he' (Lp.memLp u))
  refine ⟨hm.toLp f,?_,Lp.ext ((pull_congr hw hq hm.coeFn_toLp).trans he'.symm)⟩
  change ∀ᵐ r ∂weighted μ q w, r * hm.toLp f r ≤ 0 ∧ (r = 0 → hm.toLp f r = 0)
  filter_upwards [hm.coeFn_toLp] with r hr
  rw [hr]
  constructor
  · simpa only [f,mul_left_comm r A,← mul_assoc] using moment_nonpos hb (c (A*r))
  · rintro rfl
    have he0 : (c (A*0)).moment = 0 :=
      (congrArg (fun z => (c z).moment) (mul_zero A)).trans ((c 0).moment_zero hb)
    exact (congrArg (A * ·) he0).trans (mul_zero A)

/-- The upper inclusion follows from entropy alone. -/
theorem boundary_subset (hw : Measurable w) (hq : Measurable q) :
    (boundary μ q w).carrier ⊆ (pull μ hw hq) '' (signed (weighted μ q w)).carrier :=
  fun _ hu => hu ((signed _).image (pull μ hw hq)) (generators_signed hw hq)


/-- Reflection of q in a generator is reversed by negating its shape. -/
theorem generators_reverse {u : Lp ℝ 2 μ} (hu : u ∈ generators μ (-q) w) :
    -u ∈ generators μ q w := by
  obtain ⟨A,hA,b,hb,c,he⟩ := hu
  refine ⟨A,hA,-b,hb.neg,(fun r => Cell.reverse (c (-r))),?_⟩
  filter_upwards [Lp.coeFn_neg u,he] with x hx he'
  have harg : (c (A * (-q) x)).moment = (c (-(A * q x))).moment :=
    congrArg (fun z => (c z).moment) (mul_neg _ _)
  rw [hx,Pi.neg_apply,he',Cell.reverse_moment,harg,mul_neg]

theorem boundary_reverse {u : Lp ℝ 2 μ} (hu : u ∈ (boundary μ (-q) w).carrier) :
    -u ∈ (boundary μ q w).carrier :=
  hu ((boundary μ q w).preimage (-ContinuousLinearMap.id ℝ (Lp ℝ 2 μ)))
    (fun _ hx _ h => h (generators_reverse hx))

/-- Positive half-line cut directions. The heat-kernel limit is a separate
analytic input. -/
def PositiveCuts (μ : Measure α) (q w : α → ℝ) (Φ : ℝ → I) : Prop :=
  ∀ n k : ℕ, k ≤ n → Trace (boundary μ q w) q w
    (fun r => -(max r 0) * (Φ r : ℝ)^k * (1 - (Φ r : ℝ))^(n-k))

/-- A cut construction valid for q and −q suffices. -/
theorem two_sided (hw : Measurable w) (hq : Measurable q) (hΦ : Continuous Φ)
    (hp : PositiveCuts μ q w Φ) (hn : PositiveCuts μ (-q) w Φ) :
    Monomials ((boundary μ q w).preimage (pull μ hw hq).toContinuousLinearMap) Φ := by
  intro s hs n k hk
  apply (trace_iff hw hq (by fun_prop)).mp
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hs with rfl|rfl
  · simpa only [one_mul,neg_one_mul] using hp n k hk
  · obtain ⟨u,hu,he⟩ := hn n k hk
    refine ⟨-u,boundary_reverse hu,?_⟩
    filter_upwards [Lp.coeFn_neg u,he] with x hx he'
    simp only [hx,Pi.neg_apply,he',neg_neg,one_mul,neg_mul,mul_neg]

theorem weighted_bound (hw : Measurable w) (hq : Measurable q)
    (hb : ∀ᵐ x ∂μ, |q x| ≤ R) : ∀ᵐ r ∂weighted μ q w, |r| ≤ R := by
  apply (ae_map_iff hq.aemeasurable (measurableSet_le continuous_id.abs.measurable measurable_const)).mpr
  exact (ae_withDensity_iff (hw.enorm.pow_const 2)).mpr (hb.mono fun _ h _ => h)


/-- Theorem A.8 following the Gaussian cut step. Here only the inclusion
of the support in the positive half-line is required. -/
theorem ray_of_cuts (hw : Measurable w) (hw₂ : MemLp w 2 μ) (hq : Measurable q)
    (hR : 0 ≤ R) (hb : ∀ᵐ x ∂μ, |q x| ≤ R) (hΦ : Continuous Φ) (hi : StrictMono Φ)
    (hp : PositiveCuts μ q w Φ) (hn : PositiveCuts μ (-q) w Φ)
    {s : ℝ} (hs : |s| = 1) (F : ℝ → ℝ) (hc : Continuous F) (hf : ∀ x, 0 ≤ F x)
    (hsupp : tsupport F ⊆ Ioi 0) :
    Trace (boundary μ q w) q w (fun r => -s * F (s*r)) := by
  have : IsFiniteMeasure (weighted μ q w) := finite_weighted q hw₂
  exact (trace_iff hw hq (by fun_prop)).mpr ((two_sided hw hq hΦ hp hn).ray hΦ hi
    hR (weighted_bound hw hq hb) hs F hc hf hsupp)

/-- Corollary A.9 following the Gaussian cut step, including the zero atom. -/
theorem exact_of_cuts (hw : Measurable w) (hw₂ : MemLp w 2 μ) (hq : Measurable q)
    (hR : 0 ≤ R) (hb : ∀ᵐ x ∂μ, |q x| ≤ R) (hΦ : Continuous Φ) (hi : StrictMono Φ)
    (hp : PositiveCuts μ q w Φ) (hn : PositiveCuts μ (-q) w Φ) :
    (boundary μ q w).carrier =
      (pull μ hw hq) '' {H : Space (weighted μ q w) |
        ∀ᵐ r ∂weighted μ q w, r * H r ≤ 0 ∧ (r = 0 → H r = 0)} := by
  have : IsFiniteMeasure (weighted μ q w) := finite_weighted q hw₂
  exact identify (pull μ hw hq) (generators_signed hw hq) (two_sided hw hq hΦ hp hn)
    hΦ hi hR (weighted_bound hw hq hb)

end SingleControl.Cone
