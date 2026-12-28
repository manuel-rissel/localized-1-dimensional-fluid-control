module
public import SingleControl.ChartErrors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Uniform approximation of an odd Hamiltonian with its first derivatives -/
@[expose] public noncomputable section
namespace SingleControl.Chart
open LocalizedBoundary.Spatial Set
open scoped ContDiff

variable {f : Plane → ℝ} {R ε : ℝ}

/-- Only vanishing at the edge is needed. The approximation takes place
on the closed upper half of the square, including its straight edge. -/
theorem first_order (hf : ContDiff ℝ 2 f) (h0 : ∀ x, f (x,0) = 0)
    (hr : 0 ≤ R) (he : 0 < ε) :
    ∃ P, OddPoly P ∧ ∀ z ∈ box R, |f z - P z| ≤ ε ∧
      |X f z - X P z| ≤ ε ∧ |Y f z - Y P z| ≤ ε := by
  have hc : IsCompact (box R) := isCompact_Icc.prod isCompact_Icc
  have hD : ∀ z ∈ box R, 0 ≤ z.2 := fun _ h => h.2.1
  let δ := ε / (R+1)^2
  have hd : 0 < δ := by unfold δ; positivity
  have hm : Continuous (X (Y f)) :=
    ((Y_smooth hf).continuous_fderiv (by simp)).clm_apply continuous_const
  obtain ⟨p,hp,hp'⟩ := approximate hc hD hm.continuousOn hd
  obtain ⟨q,hq,hq'⟩ := approximate hc hD (Y_smooth hf).continuous.continuousOn hd
  obtain ⟨P,hP,hxy,hy⟩ := solve_data hp hq
  have hb : (R+1)^2*δ = ε := mul_div_cancel₀ _ (by positivity)
  refine ⟨P,hP,?_⟩
  rintro ⟨x,y⟩ hz
  have h := estimate hf hP.smooth h0 hP.zero hd.le hr
    (by rwa [hxy]) (fun t ht => by rw [hy]; exact hq' (0,t) ⟨⟨neg_nonpos.mpr hr,hr⟩,ht⟩) hz
  obtain ⟨hv,hx,hw⟩ := h
  have h₁ := mul_nonneg hr hd.le
  have h₂ := mul_nonneg (sq_nonneg R) hd.le
  exact ⟨by linarith,by linarith,by linarith⟩

end SingleControl.Chart
