module
public import SingleControl.Theorems.ScalesTail
public import Planar.DiskControl.Radial

/-! # The radial hypothesis in the shrinking-annulus test -/

@[expose] public noncomputable section
namespace SingleControl.Theorems.Scales
open Set Filter
open LocalizedBoundary LocalizedBoundary.Spatial Planar Planar.Interior Shifts TwoDisk
open SingleControl.InteriorBridge.Scales (Annuli)
open scoped Topology ContDiff
local notation "euc" => Complex.equivRealProdCLM.symm

/-- A smooth stream constant on circles and supported away from zero
is smooth as a function of the squared radius. The possible singularity
of the square root at zero is removed by the support condition. -/
theorem radial_stream {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f) (hs : 0 ∉ tsupport f)
    (hr : ∀ x y, Profile.sq x = Profile.sq y → f x = f y) :
    DiskControl.Radial 0 f := by
  let p : ℝ → Plane := fun t => (Real.sqrt t,0)
  refine ⟨f ∘ p,?_,?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro t
    by_cases ht : t = 0
    · subst t
      have hp : Continuous p := Real.continuous_sqrt.prodMk continuous_const
      have ho := (isClosed_tsupport f).isOpen_compl
      have hz : p 0 ∈ (tsupport f)ᶜ := by rw [show p 0 = 0 by ext <;> simp [p]]; exact hs
      apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
      filter_upwards [(ho.preimage hp).eventually_mem hz] with x hx
      change f (p x) = 0
      exact image_eq_zero_of_notMem_tsupport (show p x ∉ tsupport f from hx)
    exact hf.contDiffAt.comp t ((Real.contDiffAt_sqrt ht).prodMk contDiffAt_const)
  funext x
  simp only [move,sub_zero,Function.comp_apply]
  apply hr
  have hx : 0 ≤ Profile.sq x := add_nonneg (sq_nonneg _) (sq_nonneg _)
  exact (show Profile.sq (p (Profile.sq x)) = Profile.sq x by
    change (Real.sqrt (Profile.sq x))^2 + (0:ℝ)^2 = _
    rw [Real.sq_sqrt hx]; ring).symm

theorem steady_radial {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f) (hs : 0 ∉ tsupport f)
    (hr : ∀ x y, Profile.sq x = Profile.sq y → f x = f y) :
    Steady (Extension.field f) := by
  have h := radial_stream hf hs hr
  funext x
  rw [conv,WallEvolution.field_curl,← lap_eq f hf]
  exact h.cancel h.laplacian x

/-- Constructor for the exact radial data in Corollary 5.5.
No independent steady-flow or compactness premise is required. -/
def radialAnnuli (r R : ℕ → ℝ) (ψ : ℕ → Plane → ℝ)
    (hr : ∀ n, 0 < r n) (hlt : ∀ n, r n < R n) (hR : Tendsto R atTop (𝓝 0))
    (hf : ∀ n, ContDiff ℝ ∞ (ψ n)) (hn : ∀ n, ψ n ≠ 0)
    (hs : ∀ n, ∀ x ∈ tsupport (ψ n), dist (euc x) 0 ∈ Ioo (r n) (R n))
    (hψ : ∀ n x y, Profile.sq x = Profile.sq y → ψ n x = ψ n y) : Annuli where
  r := r
  R := R
  ψ := ψ
  pos := hr
  lt := hlt
  small := hR
  smooth := hf
  nonzero := hn
  shell := hs
  steady n := by
    refine steady_radial (hf n) ?_ (hψ n)
    intro h
    have h' := (hs n 0 h).1
    rw [map_zero,dist_self] at h'
    exact (hr n).not_gt h'

end SingleControl.Theorems.Scales
