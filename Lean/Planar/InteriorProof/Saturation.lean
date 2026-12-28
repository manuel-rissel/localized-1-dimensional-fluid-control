module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.InteriorProof.Anchor
public import Planar.InteriorProof.SeedLift
public import Planar.InteriorProof.WallCenters

/-!
# Local saturation for the physical seed

The fixed seed is kept in both differences. Its support is disjoint
from each moving seed, so it contributes no mixed terms. This puts
the interactions needed for the mixed interaction argument into the return space.
-/

@[expose] public noncomputable section
namespace Planar.Interior.Shifts
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial Moments
open scoped Topology ContDiff
variable {Ω Γ : Set Plane} {dom : Domain Ω Γ} {E : Submodule ℝ (X Ω)}
  {R : Returns.Rule (X Ω)} {k : Plane → ℝ} {r ρ : ℝ} {y p : Plane}

theorem translated_pairs (hc : IsClosed (E : Set (X Ω))) (hR : Returns.Stable R E)
    (hp : Tests.Paths dom Ω R) (hr : 0 < r) (hrρ : r < ρ)
    (hk : ContDiff ℝ ∞ k) (ht : HasCompactSupport k)
    (hb : ∀ x ∈ tsupport k, Profile.sq x ≤ r^2)
    (hs : selfCurl k = 0) (hs₀ : tsupport (move k p) ⊆ Ω)
    (hΩ : disk y (4*ρ) ⊆ Ω)
    (hsep : ∀ x ∈ disk y (4*ρ), ρ^2 < Profile.sq (x-p))
    (hm : ∀ u ∈ disk y (3*ρ), vortex dom k u - vortex dom k p ∈ E) :
    pairs E k y ρ := by
  have hρ := hr.trans hrρ
  have small (u : Plane) (hu : u ∈ disk y (3*ρ)) :
      tsupport (move k u) ⊆ disk y (4*ρ) := by
    intro x hx
    apply (mem_disk (by positivity : 0 < 4*ρ)).mpr
    have h := (mem_disk (by positivity : 0 < 3*ρ)).mp hu
    let e := Complex.equivRealProdCLM.symm
    exact (dist_triangle (e x) (e u) (e y)).trans_lt
      ((add_lt_add (lt_of_le_of_lt (move_radius hr hb hx) hrρ) h).trans_eq (by ring))
  have sep (u : Plane) (hu : u ∈ disk y (3*ρ)) :
      Disjoint (tsupport (move k u)) (tsupport (move k p)) := by
    refine disjoint_left.mpr fun x hx hxp => ?_
    have h := hsep x (small u hu hx)
    rw [sq_dist] at h
    exact h.not_ge (pow_le_pow_left₀ dist_nonneg ((move_radius hr hb hxp).trans hrρ.le) 2)
  intro u hu v hv
  obtain ⟨U,hU,hU₁,hU₂⟩ := difference_test dom hk ht ((small u hu).trans hΩ) hs₀
  obtain ⟨V,hV,hV₁,hV₂⟩ := difference_test dom hk ht ((small v hv).trans hΩ) hs₀
  have ht' := steady_move (u := p) hk hs
  rw [← mixed_diff (move_smooth hk u) (move_smooth hk v) (move_smooth hk p)
    ht' (sep u hu) (sep v hv)]
  have hUe : U.val ∈ E := by rw [hU]; exact hm u hu
  have hVe : V.val ∈ E := by rw [hV]; exact hm v hv
  exact steady_interaction hc hR hp hUe hVe
    hU₁ hU₂ hV₁ hV₂
    (steady_diff (move_smooth hk u) (move_smooth hk p) (steady_move hk hs) ht' (sep u hu))

end Planar.Interior.Shifts
