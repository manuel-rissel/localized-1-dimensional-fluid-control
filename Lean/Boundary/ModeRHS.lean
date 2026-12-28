module
public import Boundary.ModePassage
public import Boundary.IntervalFunctional
public import Boundary.StressPairing

/-!
# The three terms in the integrated momentum equation

Viscosity passes by weak convergence. The stress passes by strong
convergence in time L¹ with values in spatial L². The applied force
does not vary with the number of modes.
-/
@[expose] public noncomputable section
namespace LocalizedBoundary
open Set Spatial MeasureTheory Filter
open scoped InnerProductSpace Topology
variable {Ω Γ : Set Plane} {K T E : ℝ}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)

set_option maxHeartbeats 1400000 in
theorem Domain.mode_rhs_limit (h : Domain Ω Γ) (m : DirichletModes Ω)
    (l : VelocityInterpolation Ω K) (ν : ℝ) (F : Lp (H Ω) 2 τ)
    (u : ℕ → Lp (X Ω) 2 τ) (w : Lp (X Ω) 2 τ)
    (he : ∀ n, ∀ᵐ t ∂τ, ‖val Ω (u n t)‖ ≤ E) (hw : ∀ᵐ t ∂τ, ‖val Ω (w t)‖ ≤ E)
    (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
    (hL : ∀ L : Lp (X Ω) 2 τ →L[ℝ] ℝ, Tendsto (fun n => L (u n)) U (𝓝 (L w)))
    (hs : ∀ j, Tendsto (fun n => ∫ t, ‖l.stress j (u n) (he n) t - l.stress j w hw t‖ ∂τ)
      atTop (𝓝 0))
    (i : m.ι) (t : ℝ) (ht : t ∈ Icc 0 T) :
    Tendsto (fun n => ∫ r in (0:ℝ)..t, h.modalRHS m l ν F i (u n) (he n) r)
      U (𝓝 (∫ r in (0:ℝ)..t, h.modalRHS m l ν F i w hw r)) := by
  obtain ⟨L,hI⟩ := interval_functional ht
  let A := fun j : Fin 2 => (innerSL ℝ ((h.modeJet m i).val j.succ)).compLpL 2 τ
  let D := ((innerSL ℝ (curl Ω (h.modeJet m i))).compLpL 2 τ).comp ((curl Ω).compLpL 2 τ)
  have ha (j : Fin 2) : Tendsto (fun n => L (A j (l.stress j (u n) (he n)))) U
      (𝓝 (L (A j (l.stress j w hw)))) := by
    simp only [hI]
    exact (pair_limit ht _ _ _ (hs j)).mono_left hU
  have hd : Tendsto (fun n => L (D (u n))) U (𝓝 (L (D w))) := hL (L.comp D)
  have hb := tendsto_finsetSum (Finset.univ : Finset (Fin 2)) (fun j _ => ha j)
  simp only [← hI,modalRHS,map_sub,map_add,map_sum,map_smul,smul_eq_mul]
  exact (hb.const_add _).sub (hd.const_mul ν)

end LocalizedBoundary
