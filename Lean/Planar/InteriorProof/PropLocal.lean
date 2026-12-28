module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.Interior
public import Boundary.Density

/-!
# Four local moments

The local curl condition forces a polynomial representative of each annihilator.
The map of four test moments is onto on every nonempty open patch. In
particular, one can recover any polynomial pairing from a fixed test supported
in the original patch. No boundary regularity of the patch is used.
-/

@[expose] public section
noncomputable section
namespace Planar.Interior
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology ContDiff InnerProductSpace

variable {Ω Γ D : Set Plane} {E : Submodule ℝ (X Ω)}

/-- Tests are L² classes on the full region, with a smooth representative
supported in the given patch. -/
def patchTests (Ω D : Set Plane) : Submodule ℝ (Scalar Ω) where
  carrier := {u | ∃ f, Represents u f ∧ tsupport f ⊆ D}
  zero_mem' := ⟨0, ⟨contDiff_const, HasCompactSupport.zero, by simp,
    (Lp.coeFn_zero _ _ _).symm⟩, by simp⟩
  add_mem' := by
    rintro u v ⟨f,hf,hD⟩ ⟨g,hg,hD'⟩
    exact ⟨_, hf.add hg, (tsupport_add f g).trans (union_subset hD hD')⟩
  smul_mem' := by
    rintro c u ⟨f,hf,hD⟩
    exact ⟨_, hf.smul c, (tsupport_smul_subset_right (fun _ ↦ c) f).trans hD⟩

theorem patchTests_mono {A B : Set Plane} (h : A ⊆ B) :
    patchTests Ω A ≤ patchTests Ω B := by
  rintro u ⟨f,hf,hD⟩
  exact ⟨f,hf,hD.trans h⟩

/-- Local annihilation can be tested in L² on the original region. -/
theorem zero_from_patch_tests (hD : IsOpen D) (hsub : D ⊆ Ω)
    (u : Scalar Ω) (h : ∀ f ∈ patchTests Ω D, ⟪u,f⟫_ℝ = 0) :
    ∀ᵐ x ∂volume.restrict Ω, x ∈ D → u x = 0 := by
  have hloc := ((Lp.memLp u).locallyIntegrable (by norm_num)).locallyIntegrableOn D
  apply hD.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc
  intro f hf hc hs
  have hf₂ : MemLp f 2 (volume.restrict Ω) := hf.continuous.memLp_of_hasCompactSupport hc
  have hh := h (hf₂.toLp f) ⟨f,⟨hf,hc,hs.trans hsub,hf₂.coeFn_toLp.symm⟩,hs⟩
  rw [L2.inner_def] at hh
  refine Eq.trans (integral_congr_ae ?_) hh
  filter_upwards [hf₂.coeFn_toLp] with x hx
  rw [Real.inner_apply,hx,smul_eq_mul,mul_comm]

theorem pair_on_patch {u v : Scalar Ω}
    (h : ∀ᵐ x ∂volume.restrict Ω, x ∈ D → u x = v x)
    {f : Scalar Ω} (hf : f ∈ patchTests Ω D) :
    ⟪u,f⟫_ℝ = ⟪v,f⟫_ℝ := by
  obtain ⟨g,hg,hs⟩ := hf
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [h,hg.2.2.2] with x hx hgx
  by_cases hD : x ∈ D
  · rw [hx hD]
  · rw [← hgx,image_eq_zero_of_notMem_tsupport (mt (@hs x) hD)]
    simp

theorem Four.continuous (p : Four) : Continuous p.eval := by
  unfold Four.eval Profile.sq
  fun_prop

theorem Four.memLp (p : Four) (dom : Domain Ω Γ) : MemLp p.eval 2 (volume.restrict Ω) :=
  (memLp_two_iff_integrable_sq_norm p.continuous.aestronglyMeasurable).mpr
    (((p.continuous.norm.pow 2).continuousOn.integrableOn_compact
      dom.bounded.isCompact_closure).mono_set subset_closure)

/-- The class of the polynomial on the entire domain. -/
def Four.scalar (p : Four) (dom : Domain Ω Γ) : Scalar Ω := (p.memLp dom).toLp p.eval

theorem Four.coe_scalar (p : Four) (dom : Domain Ω Γ) :
    ⇑(p.scalar dom) =ᵐ[volume.restrict Ω] p.eval := (p.memLp dom).coeFn_toLp

/-- The fourth basis vector is the Euclidean radius squared. -/
abbrev MomentVector := ℝ × ℝ × ℝ × ℝ

def fourMoments (dom : Domain Ω Γ) : Scalar Ω →ₗ[ℝ] MomentVector :=
  ((innerₗ _ (Four.scalar ⟨1,0,0,0⟩ dom)).prod
    ((innerₗ _ (Four.scalar ⟨0,1,0,0⟩ dom)).prod
      ((innerₗ _ (Four.scalar ⟨0,0,1,0⟩ dom)).prod
        (innerₗ _ (Four.scalar ⟨0,0,0,1⟩ dom)))))

def fourDual (p : Four) : MomentVector →ₗ[ℝ] ℝ where
  toFun m := p.constant*m.1 + p.first*m.2.1 + p.second*m.2.2.1 + p.radial*m.2.2.2
  map_add' := by intro u v; simp; ring
  map_smul' := by intro a u; simp; ring

theorem fourDual_moments (p : Four) (dom : Domain Ω Γ) (f : Scalar Ω) :
    fourDual p (fourMoments dom f) = ⟪p.scalar dom, f⟫_ℝ := by
  let a : Four := ⟨1,0,0,0⟩
  let b : Four := ⟨0,1,0,0⟩
  let c : Four := ⟨0,0,1,0⟩
  let d : Four := ⟨0,0,0,1⟩
  have eq : p.scalar dom =
      p.constant • a.scalar dom + p.first • b.scalar dom +
      p.second • c.scalar dom + p.radial • d.scalar dom := by
    apply Lp.ext
    filter_upwards [p.coe_scalar dom, a.coe_scalar dom, b.coe_scalar dom,
      c.coe_scalar dom, d.coe_scalar dom,
      Lp.coeFn_smul p.constant (a.scalar dom), Lp.coeFn_smul p.first (b.scalar dom),
      Lp.coeFn_smul p.second (c.scalar dom), Lp.coeFn_smul p.radial (d.scalar dom),
      Lp.coeFn_add (p.constant • a.scalar dom) (p.first • b.scalar dom),
      Lp.coeFn_add (p.constant • a.scalar dom + p.first • b.scalar dom) (p.second • c.scalar dom),
      Lp.coeFn_add (p.constant • a.scalar dom + p.first • b.scalar dom +
        p.second • c.scalar dom) (p.radial • d.scalar dom)] with x hp ha hb hc hd h₁ h₂ h₃ h₄ h₅ h₆ h₇
    simp only [hp,h₇,Pi.add_apply,h₆,h₅,h₁,h₂,h₃,h₄,Pi.smul_apply,ha,hb,hc,hd]
    simp [Four.eval,a,b,c,d]
  rw [eq, inner_add_left,inner_add_left,inner_add_left]
  simp only [real_inner_smul_left]
  rfl

theorem exists_fourDual (A : MomentVector →ₗ[ℝ] ℝ) : ∃ p, fourDual p = A := by
  refine ⟨⟨A (1,0,0,0),A (0,1,0,0),A (0,0,1,0),A (0,0,0,1)⟩,?_⟩
  apply LinearMap.ext
  intro m
  have h : m.1 • ((1,0,0,0) : MomentVector) + m.2.1 • ((0,1,0,0) : MomentVector) +
      m.2.2.1 • ((0,0,1,0) : MomentVector) + m.2.2.2 • ((0,0,0,1) : MomentVector) = m := by
    ext <;> simp
  have ha := congrArg A h
  simp only [map_add,map_smul,smul_eq_mul] at ha
  rw [← ha]
  change A (1,0,0,0)*m.1 + A (0,1,0,0)*m.2.1 + A (0,0,1,0)*m.2.2.1 +
    A (0,0,0,1)*m.2.2.2 = _
  ring

end Planar.Interior
