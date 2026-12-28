module
public import SingleControl.InvisibleNormal
public import SingleControl.InletCoordinates

/-! # Harmonic extension of the physical arclength profile -/

@[expose] public noncomputable section
namespace SingleControl.Invisible
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace

variable {Ω Γ : Set Plane} {ν T : ℝ}

open EndpointRank Planar.ArcControl Planar.InletProof
open scoped ContDiff
variable {c : Arcs Ω Γ} {φ : ℝ → ℝ}

/-- The classical harmonic extension, specified at every wall point.
The inlet coordinates are the arclength coordinates, without rescaling. -/
def HarmonicExtension (c : Arcs Ω Γ) (φ : ℝ → ℝ) (z : Scalar Ω) : Prop :=
  ∃ u : Switched.Stream, u.Harmonic Ω ∧ ⇑z =ᵐ[volume.restrict Ω] u.ψ ∧
    (∀ y ∈ Ioo (0:ℝ) c.L, u.ψ (c.ξ y) = φ y) ∧
    ∀ x ∈ frontier Ω, x ∉ c.ξ '' Ioo (0:ℝ) c.L → u.ψ x = 0

theorem extension_zero (c : Arcs Ω Γ) : HarmonicExtension c 0 0 := by
  refine ⟨⟨0,contDiff_const⟩,?_,Lp.coeFn_zero ℝ 2 (volume.restrict Ω),fun _ _ => rfl,
    fun _ _ _ => rfl⟩
  intro x hx
  simp

def scaleStream (s : Switched.Stream) (r : ℝ) : Switched.Stream :=
  ⟨r • s.ψ,contDiff_const.smul s.smooth⟩

theorem scale_harmonic {s : Switched.Stream} (hs : s.Harmonic Ω) (r : ℝ) :
    (scaleStream s r).Harmonic Ω := by
  have h₁ : fderiv ℝ (scaleStream s r).ψ = r • fderiv ℝ s.ψ := by
    funext y
    exact ((s.smooth.differentiable (by simp) y).hasFDerivAt.const_smul r).fderiv
  intro y hy
  have h₂ := ((s.smooth.fderiv_right (m := ∞) (by simp)).differentiable
    (by simp) y).hasFDerivAt.const_smul r
  rw [h₁,h₂.fderiv]
  simp only [smul_apply,smul_eq_mul,← mul_add,hs y hy,mul_zero]

theorem inlet_wall (dom : Domain Ω Γ) (c : Arcs Ω Γ) {y : ℝ} (hy : y ∈ Ioo 0 c.L) :
    c.ξ y ∈ frontier Ω := by
  obtain ⟨A,_,hA⟩ := dom.arc
  have h := c.wall (Or.inl (Ioo_subset_Icc_self hy))
  exact (show Γ ⊆ frontier Ω by rw [hA]; exact inter_subset_right) h

variable (p : Densities c) (hφ : Inlet.Trace c φ) (hne : ∃ y, φ y ≠ 0)
  {d : Chart Ω (frontier Ω)} (hd : c.Aligned d)
  {w : @HarmonicLifts (Wall.pair p hφ hne) _ _ d}
  (l : @TraceLifts (Wall.pair p hφ hne) _ _ d w)

include hd in
theorem extension_lift (dom₀ : Domain Ω Γ) :
    letI : GatePair := Wall.pair p hφ hne
    ∃ (s : Switched.Stream) (Z : Scalar Ω), s.Harmonic Ω ∧ ⇑Z =ᵐ[volume.restrict Ω] s.ψ ∧
      EqOn s.ψ l.scalar.ζ (frontier Ω) ∧ HarmonicExtension c φ ((2/3:ℝ) • Z) := by
  let pa : GatePair := Wall.pair p hφ hne
  have dom := w.mean.dom
  obtain ⟨s,hs,he⟩ := dom.dirichlet_solver ⟨l.scalar.ζ,l.scalar.smooth⟩
  have hm := Injection.continuous_mem dom s.smooth.continuous
  refine ⟨s,hm.toLp _,hs,hm.coeFn_toLp,he,scaleStream s (2/3),scale_harmonic hs _,?_,?_,?_⟩
  · exact (Lp.coeFn_smul _ _).trans (hm.coeFn_toLp.const_smul _)
  · intro y hy
    let t := Planar.Wall.label c.L y
    have ht : c.inletPos t = y := by
      simp only [Arcs.inletPos,t,Planar.Wall.label,add_sub_cancel_left]
      field_simp [c.pos.ne']
    have hi := c.inlet_iff.mp (show c.inletPos t ∈ Ioo 0 c.L by rwa [ht])
    change (2/3:ℝ) * s.ψ (c.ξ y) = φ y
    rw [he (inlet_wall dom₀ c hy)]
    have h := Reversal.trace_at p hφ hne hd l hi
    rw [hd.inlet _ (Ioo_subset_Icc_self hi),ht] at h
    exact h
  · intro x hx hx'
    change (2/3:ℝ) * s.ψ x = 0
    rw [he hx]
    by_contra hn
    obtain ⟨y,hy,rfl⟩ := Reversal.trace_sub p hφ hne l ⟨hx,hn⟩
    exact hx' ⟨_,c.inlet_iff.mpr hy,(hd.inlet _ (Ioo_subset_Icc_self hy)).symm⟩

end SingleControl.Invisible
