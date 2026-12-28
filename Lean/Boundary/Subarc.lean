module

public import Boundary.Wall

/-!
# A closed control arc with room for a pole

The affine change of label y ↦ 1 + y/2 places the entire closed label
interval inside the original open chart. The old label 4 then supplies
a point of the wall outside the new chart, even when the original control
set is the entire boundary.
-/

@[expose] public section

variable [spatialPair : LocalizedBoundary.GatePair]

noncomputable section

namespace LocalizedBoundary
open Set Spatial
open scoped ContDiff

variable {Ω Γ : Set Plane}

/-- The closed arc is embedded in the control set and misses at least
one point of the boundary. -/
def Spatial.Chart.Embedded (c : Chart Ω Γ) : Prop :=
  ContinuousOn c.ξ (Icc 0 5) ∧ InjOn c.ξ (Icc 0 5) ∧ MapsTo c.ξ (Icc 0 5) Γ ∧
    ∃ x ∈ frontier Ω, x ∉ c.ξ '' Icc 0 5

theorem Domain.embedded_profiles (h : Domain Ω Γ) :
    ∃ c : Chart Ω Γ, c.Uniform ∧ (∀ y ∈ Ioo (0:ℝ) 5, vector (deriv c.ξ y) = c.L • turn (c.n y)) ∧
      c.WallPair ∧ c.Embedded := by
  obtain ⟨c,_,hc,_⟩ := h.wall_profiles
  let a (y : ℝ) := 1 + y * (1/2)
  have ha : ContDiff ℝ ∞ a := contDiff_const.add (contDiff_id.mul contDiff_const)
  have hd (y : ℝ) : HasDerivAt a (1/2) y := by
    simpa only [one_mul] using ((hasDerivAt_id' y).mul_const (1/2)).const_add 1
  have hm : MapsTo a (Icc 0 5) (Ioo 0 5) := by
    intro y hy
    unfold a
    constructor <;> linarith [hy.1,hy.2]
  have hm' : MapsTo a (Ioo 0 5) (Ioo 0 5) := fun _ hy => hm (Ioo_subset_Icc_self hy)
  have hi : Function.Injective a := by
    intro x y hxy
    unfold a at hxy
    linarith
  have hl : 0 < (1/2) * c.L := mul_pos (by norm_num) c.L_pos
  have hor (y : ℝ) (hy : y ∈ Ioo (0:ℝ) 5) :
      vector (deriv (c.ξ ∘ a) y) = ((1/2) * c.L) • turn (c.n (a y)) := by
    have hξ := ((c.smooth.contDiffAt (isOpen_Ioo.mem_nhds (hm' hy))).differentiableAt
      (by simp)).hasDerivAt
    rw [(hξ.scomp y (hd y)).deriv, Arc.vector_smul, hc _ (hm' hy), smul_smul]
  let d : Chart Ω Γ :=
    { ξ := c.ξ ∘ a
      L := (1/2) * c.L
      n := c.n ∘ a
      L_pos := hl
      smooth := c.smooth.comp ha.contDiffOn hm'
      inj := c.inj.comp hi.injOn hm'
      rate := fun _ => (1/2) * c.L
      rate_pos := fun _ => hl
      rate_smooth := contDiff_const
      rate_inlet := fun _ _ => rfl
      speed := fun y hy => by
        rw [hor y hy, norm_smul_of_nonneg hl.le, Arc.turn_norm,
          c.norm_normal (hm' hy), mul_one]
      image := c.image.comp hm'
      wall := c.wall
      normal := fun _ hy => c.normal _ (hm' hy)
      normal_smooth := c.normal_smooth.comp ha.contDiffOn hm' }
  have h4 : (4:ℝ) ∈ Ioo 0 5 := by constructor <;> norm_num
  refine ⟨d,fun _ => rfl,hor,d.wall_pair,c.smooth.continuousOn.comp ha.continuous.continuousOn hm,
    c.inj.comp hi.injOn hm,c.image.comp hm, c.ξ 4,c.wall (c.image h4),?_⟩
  rintro ⟨y,hy,he⟩
  have he' : a y = 4 := c.inj (hm hy) h4 he
  unfold a at he'
  linarith [hy.2]

end LocalizedBoundary
