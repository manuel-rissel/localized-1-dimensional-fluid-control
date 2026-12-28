module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.Layers.Strips

/-! # Comparison with separated reversal data at every scale -/

@[expose] public noncomputable section
namespace Planar.Layers
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane}
set_option maxHeartbeats 1500000

variable {dom : Domain Ω Γ} {A B C L M R S T δ κ ν r q η : ℝ}
  {z : Scalar Ω} {e : ℝ → ℝ} {V : ℝ → Plane → Vec} {D : Drift Ω}
  {u : ℝ → Scalar Ω} {W : ℝ → H Ω} {f : ℝ → Plane → ℝ}
local notation "μΩ" => volume.restrict Ω
local notation "τ" => volume.restrict (Icc (0:ℝ) S)

/-- The contraction factor in the moving-ball comparison. -/
def shrink (L S : ℝ) : ℝ := Real.exp (-((3+L)*S)) / 2

theorem shrink_pos (L S : ℝ) : 0 < shrink L S := half_pos (Real.exp_pos _)

theorem accumulated_nonneg (hd : NearDrift D V e C S) (ht : T ∈ Icc 0 S) :
    0 ≤ accumulated e T :=
  intervalIntegral.integral_nonneg_of_ae_restrict ht.1
    (ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right ht.2)
      (hd.2.mono fun _ h => h.1))

/-- The transported component Θ. The velocity field in the equation is fixed
throughout the comparison and may include the layer's own velocity. -/
structure Reversal (κ S : ℝ) (D : Drift Ω) (u : ℝ → Scalar Ω)
    (f : ℝ → Plane → ℝ) (M : ℝ) : Prop where
  path : ∃ W, WallPath κ S D u W f
  initial : u 0 = 0
  size : 0 ≤ M
  bound : ∀ t ∈ Icc 0 S, ∀ y ∈ frontier Ω, |f t y| ≤ M

theorem Reversal.start (p : Reversal κ S D u f M) :
    ∀ᵐ x ∂μΩ, |u 0 x| ≤ M := by
  rw [p.initial]
  filter_upwards [Lp.coeFn_zero ℝ 2 μΩ] with x hx
  simpa only [hx,Pi.zero_apply,abs_zero] using p.size

theorem Reversal.maximal (p : Reversal κ S D u f M) (dom : Domain Ω Γ)
    (hk : 0 < κ) (ht : T ∈ Icc 0 S) : ∀ᵐ x ∂μΩ, |u T x| ≤ M := by
  obtain ⟨_,hu⟩ := p.path
  exact hu.bound_abs dom hk.le p.start ((ae_restrict_mem measurableSet_Icc).mono p.bound) ht

/-- Compare at an arbitrary radius. Keeping this parameter free allows the
same bound to be used at every level of the layer and at the final time. -/
theorem Reversal.compare (p : Reversal κ S D u f M) (dom : Domain Ω Γ)
    (hk : 0 < κ) (ht : T ∈ Icc 0 S) (hd : NearDrift D V e C S)
    (hC : 0 ≤ C) {d : ℝ} (hq : 0 < q)
    (he : C * accumulated e T ≤ shrink L S * q)
    (hs : 2*κ ≤ (shrink L S * q)^2)
    (hb : d*κ ≤ (3/4)*(shrink L S * q)^2) :
    ∀ᵐ x ∂μΩ, Sees Ω V T 0 f x 0 0 L q → |u T x| ≤ 2*M*Real.exp (-d) := by
  obtain ⟨_,hu⟩ := p.path
  filter_upwards [hu.compare dom hk p.size p.start p.bound ht] with x hx
  intro hw
  have h := Sees.window dom.isOpen hw hd ht.2 hC hq he hs hb hk
  rw [← p.initial] at h
  simpa only [sub_zero,zero_add] using hx 0 0 d (abs_zero.trans_le p.size) le_rfl h

/-- Enlarge the distance factor once so that the small-radius geometry
also gives a valid implication at arbitrarily large radii. -/
theorem all_radii (dom : Domain Ω Γ) (hg : ReversalGeometry Ω S V f) :
    ∃ L H : ℝ, 0 ≤ L ∧ 0 < H ∧ ∀ q : ℝ, 0 < q →
      ∀ T ∈ Icc 0 S, ∀ x ∈ Ω, H*q < Metric.infDist x (frontier Ω) →
        Sees Ω V T 0 f x 0 0 L q := by
  obtain ⟨L,R,J,hL,hR,hJ,hw⟩ := hg
  obtain ⟨B,hB⟩ := dom.bounded.isCompact_closure.exists_bound_of_continuousOn
    (Metric.continuous_infDist_pt (frontier Ω)).continuousOn
  let H := max (max J 1) (B/R)
  have ht : 0 < H := zero_lt_one.trans_le ((le_max_right _ _).trans (le_max_left _ _))
  refine ⟨L,H,hL,ht,?_⟩
  intro q hq T hT x hx hd
  have hb := (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans (hB x (subset_closure hx)))
  have hr : q < R := by
    by_contra! h
    have he : B ≤ H * R := (div_le_iff₀ hR).mp (le_max_right _ _)
    exact hd.not_ge (hb.trans (he.trans (mul_le_mul_of_nonneg_left h ht.le)))
  exact (hw q hq hr).1 T hT x hx ((mul_le_mul_of_nonneg_right
    (show J ≤ H from (le_max_left _ _).trans (le_max_left _ _)) hq.le).trans_lt hd)

end Planar.Layers
