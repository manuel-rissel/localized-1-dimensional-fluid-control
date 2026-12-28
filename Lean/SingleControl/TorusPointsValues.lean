module
public import SingleControl.TorusPointsCorrected

/-! # The range of finite periodic observations is a subspace -/
@[expose] public noncomputable section
namespace SingleControl.TorusPoints
open Set Filter MeasureTheory FlowAnalysis
open Periodization PeriodicVortices PuncturedLattice LocalTorusForcing
open GreenPotentialAnalytic PeriodicLogarithmicPotential GreenHessianSingularity
open scoped Topology ContDiff
local notation "ℙ" => ℝ × ℝ
variable {ι : Type} [Fintype ι] {x e : ι → ℙ} {O : Set ℙ}

open ZeroMeanTests GreenLerayProjection GlobalVectorCalculus LocalCoreTransport
open Planar.Interior
open RealSmoothSobolev (SmoothField smooth periodic)
open PhysicalPhaseSpace (solenoidalFields)
open PhysicalMean (physicalMean)
open ControlFoundations.AdjointScalar (curl)
variable {w : ℙ → ℙ} {f g : ℙ → ℝ}

open LocalizedBoundary

def values (O : Set ℙ) (x : ι → ℙ) : Submodule ℝ (ι → ℙ) where
  carrier := {y | Realizes O x y}
  zero_mem' := by
    refine ⟨0,fun _ => 0,solenoidalFields.zero_mem,?_,?_,?_,?_,fun _ => rfl⟩
    · change (∫ _z in cell 1, (0 : ℙ)) = 0
      simp
    · exact ⟨contDiff_const,by simp [HasCompactSupport,tsupport,Function.support],by simp [tsupport,Function.support]⟩
    · intro p
      simp
    · rw [map_zero,periodize_zero]
      rfl
  add_mem' := by
    rintro a b ⟨U,f,hU,hm,hf,h₁,hc,ha⟩ ⟨V,g,hV,hn,hg,h₂,hd,hb⟩
    refine ⟨U+V,f+g,solenoidalFields.add_mem hU hV,?_,?_,?_,?_,fun i =>
      congrArg₂ (· + ·) (ha i) (hb i)⟩
    · exact (PhysicalMean.physicalMean_add U.val V.val (smooth _).continuous
        (smooth _).continuous).trans (by rw [hm,hn,add_zero])
    · exact ⟨hf.1.add hg.1,hf.2.1.add hg.2.1,
        (tsupport_add f g).trans (union_subset hf.2.2 hg.2.2)⟩
    · intro p
      simp_rw [Pi.add_apply,mul_add]
      rw [integral_add (test_integrable p hf.1 hf.2.1)
        (test_integrable p hg.1 hg.2.1),h₁,h₂,add_zero]
    · rw [map_add]
      change (curl U).val + (curl V).val = _
      rw [hc,hd]
      exact (periodize_add one_pos hf.2.1 hg.2.1).symm
  smul_mem' := by
    rintro c a ⟨U,f,hU,hm,hf,h₁,hc,ha⟩
    refine ⟨c • U,c • f,solenoidalFields.smul_mem c hU,mean_scale U c hm,?_,?_,?_,fun i =>
      congrArg (c • ·) (ha i)⟩
    · exact ⟨contDiff_const.smul hf.1,HasCompactSupport.smul_left (f := fun _ => c) hf.2.1,
        (tsupport_smul_subset_right (fun _ => c) f).trans hf.2.2⟩
    · intro p
      simp_rw [Pi.smul_apply,smul_eq_mul,mul_left_comm (p.eval _) c]
      rw [integral_const_mul,h₁,mul_zero]
    · rw [map_smul]
      change c • (curl U).val = _
      rw [hc]
      exact (periodize_smul_const 1 f c).symm

end SingleControl.TorusPoints

