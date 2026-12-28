module

public import Boundary.WallMaximum
public import Boundary.WallConstant

/-!
# Uniform bounds from the initial and boundary values

Subtract the same constant from the solution and its trace. Applying
the maximum principle to both signs also gives uniqueness for zero data.
-/

@[expose] public section
namespace LocalizedBoundary
open Set Spatial MeasureTheory

variable {Ω Γ : Set Plane} {S κ : ℝ} {D : ℝ → Scalar Ω →L[ℝ] H Ω}
  {z : ℝ → Scalar Ω} {W : ℝ → H Ω} {f : ℝ → Plane → ℝ}

theorem WallPath.upper (p : WallPath κ S D z W f) (dom : Domain Ω Γ) (hk : 0 ≤ κ)
    {M : ℝ} (hi : ∀ᵐ x ∂volume.restrict Ω, z 0 x ≤ M)
    (hb : ∀ᵐ t ∂volume.restrict (Icc (0:ℝ) S), ∀ x ∈ frontier Ω, f t x ≤ M)
    {t : ℝ} (ht : t ∈ Icc 0 S) : ∀ᵐ x ∂volume.restrict Ω, z t x ≤ M := by
  have : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.mpr dom.bounded.measure_lt_top.ne
  let c : Scalar Ω := Lp.const 2 (volume.restrict Ω) (-M)
  have he (v : Scalar Ω) : (∀ᵐ x ∂volume.restrict Ω, (v + c) x ≤ 0) ↔
      ∀ᵐ x ∂volume.restrict Ω, v x ≤ M := by
    apply Filter.eventually_congr
    filter_upwards [Lp.coeFn_add v c,Lp.coeFn_const 2 (volume.restrict Ω) (-M)] with x hx hc
    rw [hx,Pi.add_apply,show c x = -M from hc,← sub_eq_add_neg,sub_nonpos]
  have q := p.add (wall_constant κ S D p.bound p.drift (-M))
  apply (he (z t)).mp
  refine q.nonpositive dom hk ((he (z 0)).mpr hi) ?_ ht
  filter_upwards [hb] with s hs
  intro x hx
  exact sub_eq_add_neg (f s x) M ▸ sub_nonpos.mpr (hs x hx)

theorem WallPath.bound_abs (p : WallPath κ S D z W f) (dom : Domain Ω Γ) (hk : 0 ≤ κ)
    {M : ℝ} (hi : ∀ᵐ x ∂volume.restrict Ω, |z 0 x| ≤ M)
    (hb : ∀ᵐ t ∂volume.restrict (Icc (0:ℝ) S), ∀ x ∈ frontier Ω, |f t x| ≤ M)
    {t : ℝ} (ht : t ∈ Icc 0 S) : ∀ᵐ x ∂volume.restrict Ω, |z t x| ≤ M := by
  have hu := p.upper dom hk (hi.mono fun _ h => (le_abs_self _).trans h)
    (hb.mono fun _ h x hx => (le_abs_self _).trans (h x hx)) ht
  have h₀ : ∀ᵐ x ∂volume.restrict Ω, (-z) 0 x ≤ M := by
    filter_upwards [hi,Lp.coeFn_neg (z 0)] with x hx he
    rw [Pi.neg_apply,he,Pi.neg_apply]
    exact (neg_le_abs _).trans hx
  have hl := p.neg.upper dom hk h₀
    (hb.mono fun _ h x hx => (neg_le_abs _).trans (h x hx)) ht
  filter_upwards [hu,hl,Lp.coeFn_neg (z t)] with x hx hy he
  rw [Pi.neg_apply,he,Pi.neg_apply] at hy
  exact abs_le.mpr ⟨neg_le.mp hy,hx⟩

theorem WallPath.zero (p : WallPath κ S D z W f) (dom : Domain Ω Γ) (hk : 0 ≤ κ)
    (hi : ∀ᵐ x ∂volume.restrict Ω, z 0 x = 0)
    (hb : ∀ᵐ t ∂volume.restrict (Icc (0:ℝ) S), ∀ x ∈ frontier Ω, f t x = 0)
    {t : ℝ} (ht : t ∈ Icc 0 S) : z t = 0 := by
  have h := p.bound_abs dom hk (M := 0) (hi.mono fun _ hx => by simp [hx])
    (hb.mono fun _ hs x hx => by simp [hs x hx]) ht
  apply Lp.ext
  filter_upwards [h,Lp.coeFn_zero ℝ 2 (volume.restrict Ω)] with x hx he
  exact (abs_nonpos_iff.mp hx).trans he.symm

end LocalizedBoundary
