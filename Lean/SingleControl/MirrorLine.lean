module
import Boundary.Arc
public import SingleControl.MirrorSymmetry
public import SingleControl.WallReflectionCalculus
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-! # Identifying the symmetry criterion with ordinary straight lines -/

@[expose] public noncomputable section
namespace SingleControl.Reflection
open LocalizedBoundary LocalizedBoundary.Spatial Set Filter
open Planar.ArcControl Planar.InletProof SingleControl.Inlet
open scoped InnerProductSpace ContDiff Topology
variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {S : Mirror} {p : Densities c} {φ : ℝ → ℝ}

/-- The orthogonal reflection about the line of direction u through o. -/
def line (o u : Vec) (hu : ‖u‖ = 1) : Mirror where
  o := o
  L := (Submodule.span ℝ ({u} : Set Vec)).reflection
  invol := Submodule.reflection_involutive _
  anti := by
    intro v
    have h : u 0 ^ 2 + u 1 ^ 2 = 1 := by
      have he := congrArg (fun z : ℝ => z^2) hu
      simpa [PiLp.norm_sq_eq_of_L2,Fin.sum_univ_two] using he
    rw [Submodule.reflection_singleton_apply,Submodule.reflection_singleton_apply,
      hu,RCLike.ofReal_one,one_pow,div_one,div_one,two_smul,two_smul]
    ext i
    fin_cases i <;> simp [PiLp.inner_apply,Fin.sum_univ_two]
    · linear_combination -2 * v 1 * h
    · linear_combination 2 * v 0 * h

private theorem fixed_direction (S : Mirror) : ∃ u, ‖u‖ = 1 ∧ S.L u = u := by
  let e := unit 0
  by_cases h : S.L e = -e
  · exact ⟨turn e,by simp [Arc.turn_norm,e,unit],by rw [S.anti,h,map_neg,neg_neg]⟩
  · let v := S.L e + e
    have hn : v ≠ 0 := fun hz => h (eq_neg_of_add_eq_zero_left hz)
    have he : S.L v = v := by unfold v; rw [map_add,S.invol,add_comm]
    refine ⟨‖v‖⁻¹ • v,?_,by rw [map_smul,he]⟩
    rw [norm_smul_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn)]

private theorem frame (u v : Vec) (hu : ‖u‖ = 1) :
    v = ⟪u,v⟫_ℝ • u + ⟪turn u,v⟫_ℝ • turn u := by
  have h : u 0 ^ 2 + u 1 ^ 2 = 1 := by
    have he := congrArg (fun z : ℝ => z^2) hu
    simpa [PiLp.norm_sq_eq_of_L2,Fin.sum_univ_two] using he
  ext i
  fin_cases i <;> simp [PiLp.inner_apply,Fin.sum_univ_two]
  · linear_combination -v 0 * h
  · linear_combination -v 1 * h

/-- Every admissible mirror is reflection about a line. -/
theorem Mirror.as_line (S : Mirror) : ∃ o u : Vec, ∃ hu : ‖u‖ = 1, S = line o u hu := by
  obtain ⟨u,hu,he⟩ := fixed_direction S
  refine ⟨S.o,u,hu,?_⟩
  have heq : S.L = (line S.o u hu).L := by
    apply LinearIsometryEquiv.ext
    intro v
    change S.L v = (Submodule.span ℝ ({u} : Set Vec)).reflection v
    rw [Submodule.reflection_singleton_apply,hu,RCLike.ofReal_one,one_pow,div_one,two_smul]
    nth_rw 1 [frame u v hu]
    rw [map_add,map_smul,map_smul,he,S.anti,he,smul_neg]
    have hh := frame u v hu
    apply eq_sub_iff_add_eq.mpr
    calc
      _ = (⟪u,v⟫_ℝ • u + -(⟪turn u,v⟫_ℝ • turn u)) +
          (⟪u,v⟫_ℝ • u + ⟪turn u,v⟫_ℝ • turn u) := congrArg (_ + ·) hh
      _ = _ := by abel
  cases S
  cases heq
  rfl

end SingleControl.Reflection
