module
public import SingleControl.PulseArcLimit

/-! # The fine tail of an arbitrary sequence of pulse meshes -/

@[expose] public noncomputable section
namespace SingleControl.PulseRestart.Arc
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse SingleControl.Pulse.Cartesian SingleControl.Cone.Rough
open SingleControl.ImpulseGeneral SingleControl.ImpulseData
open SingleControl.ImpulseGeneral.ExtensionBounds (jet jet_path)
open Planar.WallData (Wall)
open scoped ContDiff Topology InnerProductSpace ENNReal

variable {A E Γ : Set Plane} {dom : Domain (interior A) Γ} {c : Wall dom}
  {T b d M B δ : ℝ} {q : ℝ → ℝ} {f : Frame c.L} {tube : Tube f A E δ}
  {s : Switched.Stream} {v : H1 (interior A)}
variable {κ : ℕ → Type} [∀ n, Fintype (κ n)] {m : ℕ}
  {p : ∀ n, κ n × Fin m → Slot} {h : ℕ → ℝ}

/-- Remove finitely many meshes, keeping the physical signals, slot indexing
and both limiting traces unchanged. -/
def Series.drop (u : Series c T b M d q h p) (k : ℕ) :
    Series (κ := fun n => κ (n+k)) c T b M d q (fun n => h (n+k)) (fun n => p (n+k)) where
  positive := u.positive
  before := u.before
  separated := u.separated
  scale := u.scale.comp (tendsto_add_atTop_nat k)
  plan n := u.plan (n+k)
  smooth := u.smooth
  periodic := u.periodic
  balanced := u.balanced
  initial n := u.initial (n+k)
  start := u.start
  curl_limit := u.curl_limit.comp (tendsto_add_atTop_nat k)
  body n := u.body (n+k)
  force := u.force
  forcing := u.forcing.comp (tendsto_add_atTop_nat k)
  coefficient n := u.coefficient (n+k)
  limit := u.limit
  normal n := u.normal (n+k)
  background n := u.background (n+k)
  normal₀ := u.normal₀
  background₀ := u.background₀
  factorization n := u.factorization (n+k)
  target := u.target
  normal_smooth n := u.normal_smooth (n+k)
  wall_smooth n := u.wall_smooth (n+k)
  nr := u.nr
  wr := u.wr
  wall_period n := u.wall_period (n+k)
  normal_bound n := u.normal_bound (n+k)
  wall_bound n := u.wall_bound (n+k)
  normal_strong := u.normal_strong.comp (tendsto_add_atTop_nat k)
  wall_strong := u.wall_strong.comp (tendsto_add_atTop_nat k)
  off n := u.off (n+k)
  quiet n := u.quiet (n+k)
  bv n := u.bv (n+k)
  variation n := u.variation (n+k)

/-- The additional room needed by the nonlinear restart follows from
the mesh limit. No smallness condition on the coarse meshes is required. -/
theorem Series.convergence (u : Series c T b M d q h p)
    (tube : Tube f A E δ) (hc : c.path = f.point) :
    ∀ᶠ k : ℕ in atTop, Result (u.drop k) tube hc := by
  have h₀ : Tendsto (fun n => M^2 * h n) atTop (𝓝 0) := by
    simpa using u.scale.const_mul (M^2)
  obtain ⟨N,hN⟩ := eventually_atTop.1 (h₀.eventually (gt_mem_nhds (half_pos u.separated)))
  filter_upwards [eventually_ge_atTop N] with k hk
  exact (u.drop k).pulse_convergence tube hc fun n =>
    (hN (n+k) (hk.trans (Nat.le_add_left _ _))).le

/-- A tail graph-norm limit is the limit for the whole sequence, with no
requirements on the discarded terminal values. -/
theorem whole {Ω : Set Plane} {y : ℕ → H Ω} {v : X Ω} (k : ℕ)
    (hy : ∀ᶠ n in atTop, val Ω (strongValue Ω (y (n+k))) = y (n+k))
    (hv : Tendsto (fun n => strongValue Ω (y (n+k))) atTop (𝓝 v)) :
    (∀ᶠ n in atTop, val Ω (strongValue Ω (y n)) = y n) ∧
    Tendsto (fun n => strongValue Ω (y n)) atTop (𝓝 v) := by
  refine ⟨?_,(tendsto_add_atTop_iff_nat (f := fun n => strongValue Ω (y n)) k).mp hv⟩
  obtain ⟨N,hN⟩ := eventually_atTop.1 hy
  filter_upwards [eventually_ge_atTop (N+k)] with n hn
  have he := hN (n-k) (show N ≤ n-k by omega)
  rwa [Nat.sub_add_cancel (by omega : k ≤ n)] at he

end SingleControl.PulseRestart.Arc
