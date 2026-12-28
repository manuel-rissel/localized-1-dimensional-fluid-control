module

public import Boundary.PositiveShift
public import Boundary.FirstStream
public import Boundary.OutwardArc

/-!
# Successive reversed flows near the closed inlet

Use the same local coordinate for both legs. At either endpoint both
motions strictly increase the coordinate signed toward the inlet.
Consequently every positive-time wall contact of a sufficiently short
excursion lies in the open inlet. Compactness makes the two time bounds
independent of the starting label.
-/

@[expose] public noncomputable section
namespace LocalizedBoundary
open Spatial Set Filter Metric
open scoped Topology ContDiff

variable {Ω Γ : Set Plane} {c : Chart Ω Γ} {ψ φ : Plane → ℝ}
    (X : Extension.Flow (closure Ω) ψ) (Y : Extension.Flow (closure Ω) φ)

def PointsIn (c : Chart Ω Γ) {ψ : Plane → ℝ} (g : Extension.Flow (closure Ω) ψ) : Prop :=
  ∀ y : ℝ, y = 1 ∨ y = 2 → ∀ A : Plane → ℝ,
    (∀ᶠ x in 𝓝 (c.ξ y), ContDiffAt ℝ ∞ A x ∧
      (x ∈ frontier Ω → A x ∈ Ioo (0:ℝ) 5 ∧ c.ξ (A x) = x)) →
      0 < (3-2*y) * fderiv ℝ A (c.ξ y) (-g.Z (c.ξ y))

private theorem stay_near (hx : PointsIn c X) (hy : PointsIn c Y)
    (y : ℝ) (hy' : y ∈ Icc (1:ℝ) 2) :
    ∀ᶠ p : Plane × ℝ in 𝓝 ((0,0),y), p.2 ∈ Icc (1:ℝ) 2 →
      0 ≤ p.1.1 → 0 ≤ p.1.2 → 0 < p.1.1 + p.1.2 →
      X.Φ (-p.1.2) (Y.Φ (-p.1.1) (c.ξ p.2)) ∈ frontier Ω →
      X.Φ (-p.1.2) (Y.Φ (-p.1.1) (c.ξ p.2)) ∈ c.ξ '' Ioo (1:ℝ) 2 := by
  have hi : y ∈ Ioo (0:ℝ) 5 := ⟨by linarith [hy'.1],by linarith [hy'.2]⟩
  obtain ⟨A,hA⟩ := c.coordinate_near hi
  have h₀ := hA.self_of_nhds
  have he (z : ℝ) (hz : z ∈ Ioo (0:ℝ) 5)
      (h : c.ξ z ∈ frontier Ω → A (c.ξ z) ∈ Ioo (0:ℝ) 5 ∧ c.ξ (A (c.ξ z)) = c.ξ z) :
      A (c.ξ z) = z :=
    let h' := h (c.wall (c.image hz))
    c.inj h'.1 hz h'.2
  have he₀ := he _ hi h₀.2
  let u (p : Plane × ℝ) := Y.Φ (-p.1.1) (c.ξ p.2)
  let v (p : Plane × ℝ) := X.Φ (-p.1.2) (u p)
  let l := 𝓝 (((0,0) : Plane),y)
  have ht : Tendsto (fun p : Plane × ℝ => c.ξ p.2) l (𝓝 (c.ξ y)) :=
    (c.smooth.continuousOn.continuousAt (isOpen_Ioo.mem_nhds hi)).tendsto.comp
      continuous_snd.continuousAt
  have ht₁ : Tendsto (fun p : Plane × ℝ => (p.1.1,c.ξ p.2)) l (𝓝 (0,c.ξ y)) :=
    continuous_fst.fst.continuousAt.tendsto.prodMk_nhds ht
  have hu : Tendsto u l (𝓝 (c.ξ y)) := by
    have h := (Y.joint.continuous.tendsto (-(0:ℝ),c.ξ y)).comp
      (ht₁.fst_nhds.neg.prodMk_nhds ht)
    simpa only [u,Function.comp_def,neg_zero,Y.identity] using! h
  have ht₂ : Tendsto (fun p : Plane × ℝ => (p.1.2,u p)) l (𝓝 (0,c.ξ y)) :=
    continuous_fst.snd.continuousAt.tendsto.prodMk_nhds hu
  have hv : Tendsto v l (𝓝 (c.ξ y)) := by
    have h := (X.joint.continuous.tendsto (-(0:ℝ),c.ξ y)).comp
      (ht₂.fst_nhds.neg.prodMk_nhds hu)
    simpa only [v,Function.comp_def,neg_zero,X.identity] using! h
  have hav : Tendsto (fun p => A (v p)) l (𝓝 y) := he₀ ▸ h₀.1.continuousAt.tendsto.comp hv
  have hsign : ∀ᶠ p : Plane × ℝ in l, 0 ≤ p.1.1 → 0 ≤ p.1.2 → 0 < p.1.1 + p.1.2 →
      y = 1 ∨ y = 2 → (3-2*y)*p.2 < (3-2*y)*A (v p) := by
    by_cases h : y = 1 ∨ y = 2
    · have hi' : ∀ᶠ p : Plane × ℝ in l, p.2 ∈ Ioo (0:ℝ) 5 :=
        continuous_snd.continuousAt.eventually (isOpen_Ioo.eventually_mem hi)
      filter_upwards [hi',ht₁.eventually (positive_shift Y h₀.1 (hy y h A hA)),
        ht₂.eventually (positive_shift X h₀.1 (hx y h A hA)),ht.eventually hA]
        with p hi₁ h₁ h₂ h₃ ha hb hab _
      have h₄ : A (c.ξ p.2) = p.2 := by
        exact he _ hi₁ h₃.2
      change 0 < p.1.1 → _ < (3-2*y) * A (u p) at h₁
      change 0 < p.1.2 → (3-2*y) * A (u p) < (3-2*y) * A (v p) at h₂
      rw [h₄] at h₁
      rcases eq_or_lt_of_le ha with hz | hp
      · simpa only [u,← hz,neg_zero,Y.identity,h₄] using h₂ (by linarith)
      rcases eq_or_lt_of_le hb with hz | hq
      · simpa only [v,← hz,neg_zero,X.identity] using h₁ hp
      exact (h₁ hp).trans (h₂ hq)
    exact Eventually.of_forall fun _ _ _ _ e => False.elim (h e)
  have hlo : ∀ᶠ p : Plane × ℝ in l, 1 < y → 1 < A (v p) := by
    by_cases h : 1 < y
    · exact (hav.eventually (lt_mem_nhds h)).mono fun _ h' _ => h'
    exact Eventually.of_forall fun _ h' => False.elim (h h')
  have hhi : ∀ᶠ p : Plane × ℝ in l, y < 2 → A (v p) < 2 := by
    by_cases h : y < 2
    · exact (hav.eventually (gt_mem_nhds h)).mono fun _ h' _ => h'
    exact Eventually.of_forall fun _ h' => False.elim (h h')
  filter_upwards [hlo,hhi,hsign,hv.eventually hA] with p hlo' hhi' hs hw hp ha hb hab h
  refine ⟨A (v p),⟨?_,?_⟩,(hw.2 h).2⟩
  · rcases hy'.1.eq_or_lt with he' | hlt
    · have hs' := hs ha hb hab (.inl he'.symm)
      rw [← he'] at hs'
      linarith [hp.1]
    exact hlo' hlt
  rcases hy'.2.eq_or_lt with he' | hlt
  · have hs' := hs ha hb hab (.inr he')
    rw [he'] at hs'
    linarith [hp.2]
  exact hhi' hlt

theorem inlet_motion (hx : PointsIn c X) (hy : PointsIn c Y) :
    ∃ d : ℝ, 0 < d ∧ ∀ y ∈ Icc (1:ℝ) 2, ∀ a ∈ Icc (0:ℝ) d, ∀ b ∈ Icc (0:ℝ) d,
      0 < a+b → X.Φ (-b) (Y.Φ (-a) (c.ξ y)) ∈ frontier Ω →
        X.Φ (-b) (Y.Φ (-a) (c.ξ y)) ∈ c.ξ '' Ioo (1:ℝ) 2 := by
  have hu : ∀ᶠ p : Plane in 𝓝 (0,0), ∀ y ∈ Icc (1:ℝ) 2,
      0 ≤ p.1 → 0 ≤ p.2 → 0 < p.1+p.2 → X.Φ (-p.2) (Y.Φ (-p.1) (c.ξ y)) ∈ frontier Ω →
        X.Φ (-p.2) (Y.Φ (-p.1) (c.ξ y)) ∈ c.ξ '' Ioo (1:ℝ) 2 := by
    have h' : ∀ᶠ p : Plane in 𝓝 (0,0), ∀ y ∈ Icc (1:ℝ) 2,
        y ∈ Icc (1:ℝ) 2 → 0 ≤ p.1 → 0 ≤ p.2 → 0 < p.1+p.2 →
          X.Φ (-p.2) (Y.Φ (-p.1) (c.ξ y)) ∈ frontier Ω →
          X.Φ (-p.2) (Y.Φ (-p.1) (c.ξ y)) ∈ c.ξ '' Ioo (1:ℝ) 2 :=
      isCompact_Icc.eventually_forall_of_forall_eventually (stay_near X Y hx hy)
    exact h'.mono fun _ h y hy' => h y hy' hy'
  obtain ⟨d,hd,h⟩ := Metric.mem_nhds_iff.mp hu
  refine ⟨d/2,by positivity,?_⟩
  intro y hy' a ha b hb
  apply h (show (a,b) ∈ ball ((0,0) : Plane) d from ?_) y hy' ha.1 hb.1
  rw [mem_ball,Prod.dist_eq,max_lt_iff]
  simp only [Real.dist_eq,sub_zero,abs_of_nonneg ha.1,abs_of_nonneg hb.1]
  constructor <;> linarith [ha.2,hb.2]

end LocalizedBoundary
