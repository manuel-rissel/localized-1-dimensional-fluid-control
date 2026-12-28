module
public import Boundary.Contact
public import Boundary.PathComparison

/-!
# Terminal comparison along a sequence of compression scales

For a fixed scale the comparison holds outside a single exceptional
set for all windows. Taking a countable union over a sequence preserves
this property, so the width may then depend on the observation point
and the tolerance.
-/

@[expose] public section
namespace LocalizedBoundary
open Set Spatial MeasureTheory Filter
open scoped Topology

theorem window_limit {Ω Γ : Set Plane} (dom : Domain Ω Γ) {ν S M : ℝ}
    (hν : 0 < ν) (hS : 0 < S) (hM : 0 ≤ M) {D : ℝ → Drift Ω}
    {f : ℝ → ℝ → Plane → ℝ} {e : ℝ → ℝ → ℝ} {q : TestSpace Ω} {k : ℝ → Scalar Ω}
    (hw : TransportWindows ν S D f e q k) (hq : ∀ᵐ x ∂volume.restrict Ω, |q.val x| ≤ M)
    (hf : ∀ δ t, ∀ x ∈ frontier Ω, |f δ t x| ≤ M)
    (hk : ∀ δ, ∀ᵐ x ∂volume.restrict Ω, |k δ x| ≤ M)
    {u : ℝ → ℝ → Scalar Ω}
    (hu : ∀ᶠ δ in 𝓝[>] (0:ℝ), ∃ W, WallPath (δ*ν) S (D δ) (u δ) W (f δ) ∧ u δ 0 = q.val) :
    let w := fun δ x => ((u δ S - k δ : Scalar Ω) x)
    (∀ᶠ δ in 𝓝[>] 0, AEStronglyMeasurable (w δ) (volume.restrict Ω)) ∧
    (∀ᶠ δ in 𝓝[>] 0, ∀ᵐ x ∂volume.restrict Ω, |w δ x| ≤ 2*M) ∧
    ∀ s : ℕ → ℝ, Tendsto s atTop (𝓝[>] 0) →
      ∀ᵐ x ∂volume.restrict Ω, ∀ ρ : ℝ, 0 < ρ → ∃ d : ℝ, 0 < d ∧
        ∀ᶠ n in atTop, accumulated (e (s n)) S < d →
          |w (s n) x| ≤ ρ + (2*M)*Real.exp (-d / s n) := by
  intro w
  have hcmp : ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ᵐ x ∂volume.restrict Ω,
      |w δ x| ≤ 2*M ∧ ∀ ρ d : ℝ, 0 < ρ →
        PathWindow (D δ) (δ*ν) S q.val (f δ) x (k δ x) ρ (d / δ) →
          |w δ x| ≤ ρ + (2*M)*Real.exp (-d / δ) := by
    filter_upwards [hu,self_mem_nhdsWithin] with δ h hδ
    obtain ⟨W,p,h₀⟩ := h
    have hi : ∀ᵐ x ∂volume.restrict Ω, |u δ 0 x| ≤ M := by rwa [h₀]
    have hκ := mul_pos (show 0 < δ from hδ) hν
    have ht := right_mem_Icc.mpr hS.le
    have hb := p.bound_abs dom hκ.le hi (Eventually.of_forall (hf δ)) ht
    have hp := p.compare dom hκ hM hi (fun t _ => hf δ t) ht
    rw [h₀] at hp
    filter_upwards [hb,hp,hk δ,Lp.coeFn_sub (u δ S) (k δ)] with x hx hc hx' he
    have heq : w δ x = u δ S x - k δ x := he
    rw [heq]
    constructor
    · rw [two_mul]
      exact (abs_sub _ _).trans (add_le_add hx hx')
    · intro ρ d hρ hwin
      rw [neg_div]
      exact hc _ _ _ hx' hρ.le hwin
  refine ⟨Eventually.of_forall (fun δ => Lp.aestronglyMeasurable (u δ S - k δ)),
    hcmp.mono (fun _ h => h.mono fun _ hx => hx.1),?_⟩
  intro s hs
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hs.eventually hcmp)
  filter_upwards [hw s hs,ae_all_iff.mpr (fun n => eventually_imp_distrib_left.mpr (hN n))]
    with x hwin hx
  intro ρ hρ
  obtain ⟨d,hd,h⟩ := hwin ρ hρ
  refine ⟨d,hd,?_⟩
  filter_upwards [h,eventually_ge_atTop N] with n hn hn'
  exact fun hsmall => (hx n hn').2 ρ d hρ (hn hsmall)

end LocalizedBoundary
