module

public import Boundary.Program
public import Boundary.TransitIntegral
public import Boundary.Rate

/-!
# The pairing of a transported test with the terminal target

The area element for a displacement increment dx and a normalized inlet
increment dy is d f(y) dx dy. The vorticity carried by this area is
f(y) a(t,x)/L. This accounts for the different normalizations of f in
the two factors below.
-/

@[expose] public section

variable [spatialPair : LocalizedBoundary.GatePair]

noncomputable section
namespace LocalizedBoundary
open Set Filter MeasureTheory Spatial

variable {Ω Γ : Set Plane} {c : Chart Ω Γ} {flow : SteadyFlow c}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {S : ℝ} {s : TestSpace Ω} {R : E →L[ℝ] TestSpace Ω} {a : E →ᵃ[ℝ] (Plane → ℝ)}

/-- The boundary value of the test transported backwards by the steady flow. -/
def adjointTrace (flow : SteadyFlow c) (S : ℝ) (φ : TestSpace Ω) : Plane → ℝ :=
  Transit.inflow S Ω (Ioo 1 2) flow.Φ c.ξ (representative Ω φ)

def cellSource (flow : SteadyFlow c) (S : ℝ) (w φ : TestSpace Ω) (u : Plane) : ℝ :=
  adjointTrace flow S φ u * adjointTrace flow S w u * (GatePair.cut u.2 * GatePair.f u.2)

def rate (flow : SteadyFlow c) (S : ℝ) (w φ : TestSpace Ω) (t : ℝ) : ℝ :=
  ∫ y in Ioo (1:ℝ) 2, cellSource flow S w φ (t,y)

theorem rate_data (hΩ : IsOpen Ω) (hk : IsCompact (closure Ω)) (hne : Ω.Nonempty)
    (hS : 0 < S) (hr : ∀ u ∈ flow.region, u.1 < S) (w φ : TestSpace Ω) :
    Continuous (rate flow S w φ) ∧
    (∃ L : ℝ, ∀ x ∈ Icc 0 S, ∀ y ∈ Icc 0 S,
      |rate flow S w φ x - rate flow S w φ y| ≤ L * |x-y|) ∧
    (∫ t in (0:ℝ)..S, rate flow S w φ t) = testFunctional Ω φ w.val := by
  obtain ⟨ho,hbij,_⟩ := flow.coordinates hΩ hk hne
  have sm (v : TestSpace Ω) : ContDiff ℝ (⊤ : ℕ∞) (adjointTrace flow S v) := by
    obtain ⟨hw,hc,hs,_⟩ := representative_spec hΩ v
    exact (Transit.smooth_inflow ho hbij flow.smooth flow.nonsingular hr hw hc hs).1
  have hu : ContDiff ℝ (⊤ : ℕ∞) (cellSource flow S w φ) :=
    ((sm φ).mul (sm w)).mul (GatePair.cut_density_smooth.comp contDiff_snd)
  obtain ⟨hc,hl⟩ := integrated_rate (S := S) hu
  refine ⟨hc, hl, ?_⟩
  rw [testFunctional_apply]
  apply Transit.terminal_pairing (p := fun t y => adjointTrace flow S φ (t,y))
    (h := fun y => GatePair.cut y * GatePair.f y) hS.le ho hr hbij
    (flow.smooth.differentiableOn (by simp)) flow.jacobian _ (testProduct_integrable φ w)
  intro u hu'
  have eq : Transit.reverseTime S (S - u.1, u.2) = u :=
    Transit.reverseTime_reverseTime S u
  simp only [adjointTrace, Transit.inflow, Function.comp_apply, eq, indicator_of_mem hu']

def atEntry (c : Chart Ω Γ) (a p : Plane → ℝ) (t y x : ℝ) : ℝ :=
  (p (t,y) * GatePair.f y * inletCurl c y) * a (t,x)

theorem InflowProgram.entry_integral (hp : InflowProgram flow S s R a)
    (q : E) (φ : TestSpace Ω) (t : ℝ) :
    (∫ y in (1:ℝ)..2, ∫ x in (0:ℝ)..GatePair.cut y,
      atEntry c (a q) (adjointTrace flow S φ) t y x) = rate flow S (s + R q) φ t := by
  rw [intervalIntegral.integral_of_le (by norm_num : (1:ℝ) ≤ 2), integral_Ioc_eq_integral_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro y hy
  have h := hp.retained q t y hy
  change _ = adjointTrace flow S φ (t,y) * desired flow S s R q (t,y) *
    (GatePair.cut y * GatePair.f y)
  simp only [atEntry, intervalIntegral.integral_const_mul]
  linear_combination (adjointTrace flow S φ (t,y) * GatePair.f y) * h

/-- Local information about one cell. The old particles have an integral
remainder. For new particles we require the signed-depth estimate and
the test movement bound on each inlet slice. -/
def ParticleCell (c : Chart Ω Γ) (a p : Plane → ℝ) (d t C B L M inc : ℝ) : Prop :=
  0 ≤ B ∧ 0 ≤ L ∧
    ∃ (keep : ℝ → Set ℝ) (V : ℝ → ℝ → ℝ),
    (∀ y ∈ Ioc (1:ℝ) 2, RetainedSlice d B L M (GatePair.cut y) (keep y)
      (atEntry c a p t y) (V y)) ∧
    IntervalIntegrable (fun y => ∫ x in keep y, V y x) volume (1:ℝ) 2 ∧
    IntervalIntegrable (fun y => ∫ x in (0:ℝ)..GatePair.cut y,
      atEntry c a p t y x) volume (1:ℝ) 2 ∧
    |inc - d * ∫ y in (1:ℝ)..2, ∫ x in keep y, V y x| ≤ C*d^2

/-- These are the estimates required from the transport problem before
taking a single limit. No convergence or endpoint accuracy occurs here. -/
def ParticleEstimates (flow : SteadyFlow c) (S : ℝ) (a : E →ᵃ[ℝ] (Plane → ℝ))
    (Y : ℕ → E →ᵃ[ℝ] Vorticity Ω) : Prop :=
  ∀ p : E, (∃ M : ℝ, ∀ n, ‖Y n p‖ ≤ M) ∧
    ∀ φ : TestSpace Ω, ∃ (A : ℕ → ℕ → ℝ) (C B L M : ℝ),
      (∀ᶠ n in atTop, A n 0 = 0) ∧
      (∀ᶠ n in atTop, A n n = testFunctional Ω φ (Y n p)) ∧
      (∀ᶠ n : ℕ in atTop, ∀ j < n,
        ParticleCell c (a p) (adjointTrace flow S φ) (S/n) (j*(S/n))
          C B L M (A n (j+1) - A n j))

theorem ParticleEstimates.transport (hΩ : IsOpen Ω) (hk : IsCompact (closure Ω))
    (hne : Ω.Nonempty) (hS : 0 < S) (hp : InflowProgram flow S s R a)
    {Y : ℕ → E →ᵃ[ℝ] Vorticity Ω} (he : ParticleEstimates flow S a Y) :
    TransportBounds S Y (regularFamily (TestSpace Ω) s R) := by
  intro p
  obtain ⟨hb, h⟩ := he p
  refine ⟨hb, range (testFunctional Ω), testFunctional_dense hΩ, ?_⟩
  rintro _ ⟨φ,rfl⟩
  obtain ⟨A,C,B,L,M,h0,hn,hc⟩ := h φ
  obtain ⟨hg,⟨H,hl⟩,ht⟩ := rate_data hΩ hk hne hS hp.reach (s + R p) φ
  refine ⟨A, rate flow S (s + R p) φ, C, B, L, M, H, hg, hl, h0, hn, ht, ?_⟩
  filter_upwards [hc] with n hcell
  intro j hj
  obtain ⟨hb',hl',K,V,hret,hv,hu,hinc⟩ := hcell j hj
  refine ⟨hb',hl',GatePair.cut,?_,K,_,V,hret,hv,hu,hinc,hp.entry_integral p φ _⟩
  intro y hy
  have h := GatePair.ratio_closed (Ioc_subset_Icc_self hy)
  unfold GatePair.cut inletThreshold
  constructor <;> linarith [h.1,h.2]

end LocalizedBoundary
