module
public import SingleControl.PulseArcPlan
public import SingleControl.PulseUniformBackground

/-! # Arclength traces and physical convergence assumptions -/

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
variable {κ : ℕ → Type} {m : ℕ}
  {p : ∀ n, κ n × Fin m → Slot} {h : ℕ → ℝ}

/-- Smooth traces on the physical wall. Both the uniform spatial norms
and convergence use arclength derivatives of orders zero, one and two. -/
structure Series (c : Wall dom) (T b M d : ℝ) (q : ℝ → ℝ)
    (h : ℕ → ℝ) (p : ∀ n, κ n × Fin m → Slot) where
  positive : 0 < b
  before : b < T
  separated : 0 < d
  scale : Tendsto h atTop (𝓝 0)
  plan : ∀ n, Plan A c.L T b M d (h n) (p n)
  smooth : ContDiff ℝ ∞ q
  periodic : Function.Periodic q c.L
  balanced : (∫ x in (0:ℝ)..c.L, q x) = 0
  initial : ℕ → Scalar (interior A)
  start : Scalar (interior A)
  curl_limit : Tendsto initial atTop (𝓝 start)
  body : ℕ → Lp (H (interior A)) 2 (time T)
  force : Lp (H (interior A)) 2 (time T)
  forcing : Tendsto body atTop (𝓝 force)
  coefficient : ℕ → ℝ → ℝ
  limit : ℝ → ℝ
  normal : ℕ → ℝ → ℝ → ℝ
  background : ℕ → ℝ → ℝ → ℝ
  normal₀ : ℝ → ℝ → ℝ
  background₀ : ℝ → ℝ → ℝ
  factorization : ∀ n t r, normal n t r = coefficient n t * q r
  target : ∀ t r, normal₀ t r = limit t * q r
  normal_smooth : ∀ n, ContDiff ℝ ∞ (Function.uncurry (normal n))
  wall_smooth : ∀ n, ContDiff ℝ ∞ (Function.uncurry (background n))
  nr : ContDiff ℝ ∞ (Function.uncurry normal₀)
  wr : ContDiff ℝ ∞ (Function.uncurry background₀)
  wall_period : ∀ n t, Function.Periodic (background n t) c.L
  normal_bound : ∀ n, ∀ᵐ t ∂time T, ‖ExtensionBounds.jet c (normal_smooth n) t‖ ≤ M
  wall_bound : ∀ n, ∀ᵐ t ∂time T, ‖ExtensionBounds.jet c (wall_smooth n) t‖ ≤ M
  normal_strong : Tendsto (fun n => jet_path c (normal_smooth n) T) atTop (𝓝 (jet_path c nr T))
  wall_strong : Tendsto (fun n => jet_path c (wall_smooth n) T) atTop (𝓝 (jet_path c wr T))
  off : ∀ n, ∀ t ∈ Icc b T, normal n t = 0
  quiet : ∀ n, ∀ t ∈ Icc b T, background n t = 0
  bv : ∀ n i, BoundedVariationOn (ExtensionBounds.jet c (wall_smooth n))
    (Icc (((plan n).cell.J i).stop - h n) ((plan n).cell.J i).stop)
  variation : ∀ n i, (eVariationOn (ExtensionBounds.jet c (wall_smooth n))
    (Icc (((plan n).cell.J i).stop - h n) ((plan n).cell.J i).stop)).toReal ≤ M

/-- A choice of spatial extension and a common bound. These estimates
are all derived from the data in Series. -/
structure Bounds (u : Series c T b M d q h p) (f : Frame c.L)
    (s : Switched.Stream) (v : H1 (interior A)) (B : ℝ) where
  ext : Planar.WallData.Extension c
  const : ℝ
  estimate : ExtensionBounds.Estimate (interior A) ext.apply const
  normal : NormalProfile.Lift dom f q s v
  fine : ∀ n, M^2 * h n ≤ d/2
  positive : 0 < B
  scale : M ≤ B
  cost : ImpulseGeneral.factor dom * const * M ≤ B
  wind : ∀ᵐ x ∂volume.restrict (interior A), ‖v.val 0 x‖ ≤ B
  speed : ∀ n, ∀ᵐ t ∂time T, ∀ᵐ x ∂volume.restrict (interior A),
    ‖(NormalProfile.amplitude q (u.coefficient n) t • v.val 0 : H (interior A)) x‖ ≤ B
  bg : ∀ n, Ambient dom T B (NormalProfile.amplitude q (u.coefficient n))
    (⇑(u.body n)) (ExtensionBounds.lift ext (u.background n))

theorem Series.bounds (u : Series c T b M d q h p)
    (tube : Tube f A E δ) (hf : ∀ n, M^2 * h n ≤ d/2) :
    ∃ s v B, Nonempty (Bounds u f s v B) := by
  obtain ⟨s,v,hv,_⟩ := NormalProfile.select tube dom u.smooth u.periodic u.balanced
  obtain ⟨e,K,he⟩ := ExtensionBounds.fixed_extension c
  have ht := u.positive.trans u.before
  obtain ⟨R,hR⟩ := NormalProfile.background_bounds he u.periodic hv u.normal_smooth
    u.factorization u.wall_smooth u.wall_period
    (fun n => NormalProfile.trace_bound ht (u.normal_smooth n) (u.normal_bound n))
    (fun n => NormalProfile.trace_bound ht (u.wall_smooth n) (u.wall_bound n)) u.forcing
  have hB := hR R le_rfl
  have hc := hB.2.2.2.2
  exact ⟨s,v,R,⟨⟨e,K,he,hv,hf,hB.1,hB.2.1,hB.2.2.1,hB.2.2.2.1,
    fun n => (hc n).1,fun n => Classical.choice (hc n).2⟩⟩⟩

end SingleControl.PulseRestart.Arc
