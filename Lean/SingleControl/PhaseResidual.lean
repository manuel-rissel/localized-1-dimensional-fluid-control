module
public import SingleControl.PhaseDilation
import Mathlib.Tactic.Abel

/-! # The residual of a time dilation with a varying Euler force -/

@[expose] public noncomputable section
namespace SingleControl.Phases
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar Planar.Interior Passage WallEvolution
open SingleControl.OrbitDifference
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane} {dom : Domain Ω Γ} {Y P : Motion Ω} {s t c h a S ε : ℝ}
  {E : Submodule ℝ (X Ω)}

def error (Y : Motion Ω) (c h t : ℝ) :=
  (difference Y c h t).2.2.1 (quotient Y c h t)

theorem small (Y : Motion Ω) (c S : ℝ) (he : 0 < ε) :
    ∀ᶠ h in 𝓝 (0:ℝ), ∀ t ∈ Icc 0 S, ‖error Y c h t‖ < ε := by
  apply uniform_lt isCompact_Icc (f := fun h t => ‖error Y c h t‖)
  · have hd : Continuous (fun p : ℝ × ℝ => difference Y c p.1 p.2) :=
      (((continuous_const (y := 1)).add continuous_fst).smul (Y.cont.comp
        (continuous_snd.add (continuous_fst.mul (continuous_snd.sub (continuous_const (y := c))))))).sub
        (Y.cont.comp continuous_snd)
    exact (hd.snd.snd.fst.clm_apply (quotient_continuous Y c)).norm
  intro t _
  rw [error,difference,time,zero_mul,add_zero,add_zero,one_smul,sub_self]
  change ‖(0 : Scalar Ω →L[ℝ] Scalar Ω) _‖ < ε
  rwa [zero_apply,norm_zero]

theorem scaled {X D : Data Ω} {w : Scalar Ω} (hw : w = D.1 - selfAdvection X) (a : ℝ) :
    a • (a • w) = a • (a • D.1) - selfAdvection (a • X) := by
  rw [hw,smul_sub,smul_sub]
  change _ = _ - (a • X.2.2.1) (a • X.1)
  rw [smul_apply,map_smul]
  rfl

theorem residual {D F : Data Ω} (hh : h ≠ 0)
    (hD : Y.r t = D.1 - selfAdvection (Y.q t))
    (hF : Y.r (time c h t) = F.1 - selfAdvection (Y.q (time c h t))) :
    defect 0 (Y.q t) ((family Y c h).q t) ((family Y c h).r t) +
      (h⁻¹ • ((1+h) • ((1+h) • F) - D)).1 = error Y c h t := by
  let V := (1+h) • Y.q (time c h t)
  let Z := Y.q t
  let W := (1+h) • ((1+h) • F.1)
  have eq : defect 0 Z (V-Z) (W - selfAdvection V - (D.1 - selfAdvection Z)) +
      (W - D.1) = selfAdvection (V-Z) := by
    rw [← difference_equation,defect_zero,defect_zero]
    abel
  change defect 0 Z (h⁻¹ • (V-Z))
    (h⁻¹ • ((1+h) • ((1+h) • Y.r (time c h t)) - Y.r t)) + h⁻¹ • (W-D.1) = _
  rw [hom_smul,scaled hF,hD,← smul_add,eq,error,← family_value Y c t hh]
  exact (map_smul (V-Z).2.2.1 h⁻¹ (V-Z).1).symm

theorem correctable (hy : Energy.Along dom E Y 0 S) (hs : s ∈ Icc 0 S) (hc : c ∈ Icc 0 S)
    (hh : h ∈ Ico (-1:ℝ) 0) (he : ∀ t ∈ Icc 0 S, ‖error Y c h t‖ < ε) :
    Correctable dom E Y (family Y c h) s S ε := by
  intro t ht
  have ht' : t ∈ Icc 0 S := ⟨hs.1.trans ht.1,ht.2⟩
  obtain ⟨hZ,D,hd,hD,hd'⟩ := hy t ht'
  obtain ⟨hV,F,hf,hF,hf'⟩ := hy _ (time_mem hc ht' (Ico_subset_Icc_self hh))
  refine ⟨(valid dom).smul_mem _ ((valid dom).sub_mem ((valid dom).smul_mem _ hV) hZ),
    h⁻¹ • ((1+h) • ((1+h) • F) - D),(valid dom).smul_mem _
    ((valid dom).sub_mem ((valid dom).smul_mem _ ((valid dom).smul_mem _ hf)) hd),?_,?_⟩
  · simp only [state,Prod.smul_fst,Prod.fst_sub,map_smul,map_sub]
    exact E.smul_mem _ (E.sub_mem (E.smul_mem _ (E.smul_mem _ hF)) hD)
  rw [residual hh.2.ne hd' hf']
  exact he _ ht'

end SingleControl.Phases
