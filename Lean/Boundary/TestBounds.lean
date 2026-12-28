module

public import Boundary.Characteristics

/-!
# Uniform estimates for smooth pullbacks

The derivatives of a compactly supported test along smooth fields remain
compactly supported, even if the fields themselves have no global derivative
bounds. Applying the mean value theorem on space-time gives one constant
for every spatial slice and for the time derivative.
-/

@[expose] public section

variable [spatialPair : LocalizedBoundary.GatePair]

noncomputable section
namespace LocalizedBoundary
open Set Filter Spatial

namespace Characteristics

section Bounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ}

omit spatialPair in
/-- Every sufficiently large constant bounds the oscillation quotient. -/
theorem smooth_lip (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hc : HasCompactSupport f) :
    ∀ᶠ L : ℝ in atTop, ∀ z w, |f w - f z| ≤ L * ‖w-z‖ := by
  obtain ⟨C,hC⟩ := (hc.fderiv ℝ).exists_bound_of_continuous
    (hf.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).continuous
  filter_upwards [eventually_ge_atTop C] with L hL
  intro z w
  rw [← Real.norm_eq_abs]
  exact (convex_univ : Convex ℝ (univ : Set E)).norm_image_sub_le_of_norm_fderiv_le
    (fun x _ => hf.differentiable (by simp) x) (fun x _ => (hC x).trans hL)
    (mem_univ z) (mem_univ w)

omit spatialPair in
theorem directional_lip (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hc : HasCompactSupport f)
    {V : E → E} (hV : ContDiff ℝ (⊤ : ℕ∞) V) :
    ∀ᶠ L : ℝ in atTop, ∀ z w,
      |fderiv ℝ f w (V w) - fderiv ℝ f z (V z)| ≤ L * ‖w-z‖ := by
  apply smooth_lip ((hf.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply hV)
  refine (hc.fderiv ℝ).mono ?_
  intro x h hx
  exact h (by simp [hx])

end Bounds

variable {X Y : Plane → Plane} {p : ℝ × Plane → ℝ}

omit spatialPair in
theorem slice_along (hp : ContDiff ℝ (⊤ : ℕ∞) p) (t : ℝ) (z : Plane) :
    along (fun x => p (t,x)) X z = fderiv ℝ p (t,z) (0,X z) := by
  have h := (hp.differentiable (by simp) (t,z)).hasFDerivAt.comp z
    ((hasFDerivAt_const (𝕜 := ℝ) (c := t) z).prodMk (hasFDerivAt_id (𝕜 := ℝ) z))
  unfold along
  rw [show fderiv ℝ (fun x => p (t,x)) z = _ from h.fderiv]
  rfl

omit spatialPair in
theorem slice_lip (hp : ContDiff ℝ (⊤ : ℕ∞) p) (hpc : HasCompactSupport p)
    (hX : ContDiff ℝ (⊤ : ℕ∞) X) :
    ∀ᶠ L : ℝ in atTop, ∀ (t : ℝ) (z w : Plane),
      |along (fun x => p (t,x)) X w - along (fun x => p (t,x)) X z| ≤ 2*L * ‖w-z‖ := by
  have hV : ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × Plane => ((0:ℝ), X q.2)) :=
    contDiff_const.prodMk (hX.comp contDiff_snd)
  filter_upwards [eventually_ge_atTop (0:ℝ),directional_lip hp hpc hV] with L hL h
  intro t z w
  rw [slice_along hp, slice_along hp]
  have he : ‖(t,w) - (t,z)‖ = ‖w-z‖ := by
    rw [Prod.norm_def]
    simp
  exact (h (t,z) (t,w)).trans (by rw [he]; gcongr; linarith)

omit spatialPair in
theorem space_time_lip (hp : ContDiff ℝ (⊤ : ℕ∞) p) (hpc : HasCompactSupport p) :
    ∀ᶠ L : ℝ in atTop, ∀ (t s : ℝ) (z w : Plane),
      |p (s,w) - p (t,z)| ≤ L * (|s-t| + ‖w-z‖) := by
  filter_upwards [eventually_ge_atTop (0:ℝ),smooth_lip hp hpc] with L hL h
  intro t s z w
  apply (h (t,z) (s,w)).trans
  apply mul_le_mul_of_nonneg_left _ hL
  rw [Prod.norm_def]
  exact max_le (by simp [Real.norm_eq_abs]) (le_add_of_nonneg_left (abs_nonneg _))

/-- The test can be formed with a single constant after the geometric
conditions have been verified independently. -/
theorem makeTest {Ω Γ : Set Plane} {c : Chart Ω Γ} {A m S : ℝ} {depth : Plane → ℝ}
    (hX : ContDiff ℝ (⊤ : ℕ∞) X) (hY : ContDiff ℝ (⊤ : ℕ∞) Y)
    (hp : ContDiff ℝ (⊤ : ℕ∞) p) (hpc : HasCompactSupport p)
    (hd : ContDiff ℝ (⊤ : ℕ∞) depth) (hdc : HasCompactSupport depth)
    (speed : 1 ≤ A) (lower : 0 < m)
    (region : ∀ z, z ∈ Ω ↔ 0 < depth z)
    (wall : ∀ y ∈ Ioc (1:ℝ) 2, depth (c.ξ y) = 0)
    (normal : ∀ y ∈ Ioc (1:ℝ) 2, along depth X (c.ξ y) = inlet c y ∧
      along depth Y (c.ξ y) = GatePair.ratio y * inlet c y)
    (active : ∀ t, ∀ y ∈ Ioc (1:ℝ) 2, p (t,c.ξ y) ≠ 0 → m ≤ inlet c y)
    (collar : ∀ t, ∀ z ∈ Ω, p (t,z) ≠ 0 → depth z < m →
      m ≤ along depth X z ∧ ∃ y ∈ Icc (1:ℝ) 2, along depth Y z = y * along depth X z) :
    ∃ (L : ℝ) (u : Test c X Y A L m S), ∀ t z, u.p t z = p (t,z) := by
  let pt := fun q : ℝ × Plane => fderiv ℝ p q (1,0)
  have ht : ContDiff ℝ (⊤ : ℕ∞) pt :=
    (hp.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const
  obtain ⟨B,hB⟩ := hpc.exists_bound_of_continuous hp.continuous
  have h₁ := (eventually_ge_atTop (0:ℝ)).and ((eventually_ge_atTop B).and
    ((smooth_lip hd hdc).and ((directional_lip hd hdc hX).and (directional_lip hd hdc hY))))
  have h₂ := (space_time_lip hp hpc).and ((space_time_lip ht (hpc.fderiv_apply ℝ (1,0))).and
    ((slice_lip hp hpc hX).and (slice_lip hp hpc hY)))
  obtain ⟨L,⟨hL,hLB,hD,hDX,hDY⟩,hP,hT,hPX,hPY⟩ := (h₁.and h₂).exists
  have hdiff := hp.differentiable (by simp)
  refine ⟨L,⟨fun t z => p (t,z),fun t z => pt (t,z),depth,speed,hL,lower,region,wall,normal,
      ⟨hd.differentiable (by simp),hDX,hDY⟩,hD,?_,?_,hT,hP,?_,?_,active,collar⟩,fun _ _ => rfl⟩
  · intro t
    exact ⟨hdiff.comp (differentiable_const t |>.prodMk differentiable_id),hPX t,hPY t⟩
  · intro t z
    exact (hdiff (t,z)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id' t).prodMk (hasDerivAt_const t z))
  · intro t z
    rw [← Real.norm_eq_abs]
    exact (hB (t,z)).trans hLB
  · exact fun t _ z _ => hdiff (t,z)

end Characteristics
end LocalizedBoundary
