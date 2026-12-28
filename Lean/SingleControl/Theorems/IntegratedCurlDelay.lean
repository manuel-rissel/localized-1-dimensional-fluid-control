module
public import SingleControl.Theorems.IntegratedCurlPhysical
import Mathlib.Tactic.Positivity

/-! # The delayed integral of the curl-gradient difference -/

@[expose] public noncomputable section
namespace SingleControl.Theorems.IntegratedCurl
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Reset
open scoped Topology InnerProductSpace

variable {Ω Γ : Set Plane} {ν μ κ K T s a b t E R C H₀ d : ℝ}
  {F G : ℝ → H Ω} {x y : H Ω}
  {u : EnergyVelocity Ω ν T x F} {v : EnergyVelocity Ω μ T y G}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)

private theorem error_after (ha : 0 ≤ a) (has : a ≤ s) (hst : s ≤ T)
    (hf : MemLp F 2 τ) (hg : MemLp G 2 τ) {z e D : ℝ}
    (hz : z ≤ C * (e + cost (F-G) a T + D)) (he : 0 ≤ e) :
    z + cost ((fun r => F (s+r))-(fun r => G (s+r))) 0 (T-s) + D ≤
      (C+1)*(e + cost (F-G) a T + D) := by
  have h : cost ((fun r => F (s+r))-(fun r => G (s+r))) 0 (T-s) ≤ cost (F-G) a T := by
    change cost (fun r => (F-G) (s+r)) 0 (T-s) ≤ _
    rw [shifted_cost _ hst]
    exact cost_mono (Ioo_subset_Ioo_left has)
      ((hf.sub hg).mono_measure (Measure.restrict_mono_set _ (Icc_subset_Icc_left ha)))
  linarith only [hz,h,he]

private theorem at_zero {w : EnergyVelocity Ω ν (T-s) (u.U s) (fun r => F (s+r))}
    (p : CurlPath w) (hst : s ≤ T) {j : X Ω} (hj : val Ω j = u.U s) :
    p.z 0 = curl Ω j :=
  (p.value _ (left_mem_Icc.mpr (sub_nonneg.mpr hst)) j (hj.trans w.initial.symm)).symm

/-- The positive delay estimate with a common lower bound on delay and
viscosity. The force and velocity error are measured starting exactly at a.
It holds for every representative of the two positive-time curl paths. -/
theorem delayed (dom : Domain Ω Γ) (hκ : 0 < κ) (H₀ : ℝ)
    (hd : 0 < d) (hE : 0 ≤ E) (hR : 0 ≤ R) :
    ∃ C ≥ 0, ∀ {T ν μ a b : ℝ}, 0 ≤ a → d ≤ b-a → b ≤ T → T ≤ H₀ → κ ≤ ν → κ ≤ μ →
      ∀ {y : H Ω} {G : ℝ → H Ω} (v : EnergyVelocity Ω μ T y G),
      MemLp G 2 (volume.restrict (Icc 0 T)) → ‖v.U a‖^2 ≤ E → cost G a T ≤ R →
      ∀ {x : H Ω} {F : ℝ → H Ω} (u : EnergyVelocity Ω ν T x F),
      MemLp F 2 (volume.restrict (Icc 0 T)) →
      ∀ (p : PositiveCurl u b) (q : PositiveCurl v b),
      (⨆ t : Icc b T, ‖strongValue Ω (u.U t)-strongValue Ω (v.U t)‖^2) +
        (∫ t in Icc b T, ‖p.G t-q.G t‖^2) ≤
        C * (‖u.U a-v.U a‖^2 + cost (F-G) a T + (ν-μ)^2) := by
  obtain ⟨B,hB,L,hL,h⟩ := physical_selection dom hκ H₀ hd hE hR
  obtain ⟨D,hD,h'⟩ := uniform_strong dom hκ H₀ hB hR
  let H := ‖(reconstruction dom.curl_bijective).toContinuousLinearMap‖
  refine ⟨(H^2+(κ/2)⁻¹) * (D*(L+1)),by positivity,?_⟩
  intro T ν μ a b ha hab hb hH hν hμ y G v hg hy hr x F u hf p q
  obtain ⟨s,hs,j,k,hj,hk,h₁,h₂⟩ := h ha hab hb hH hν hμ v hg hy hr u hf
  have hs₀ := ha.trans hs.1.le
  have hst := hs.2.trans_le hb
  obtain ⟨r,hu,_,⟨P⟩⟩ := u.after dom (dom.strong_evolution (hκ.trans_le hν)) hf
    (s := s) ⟨hs₀,hst⟩ j hj
  obtain ⟨w,hv,_,⟨Q⟩⟩ := v.after dom (dom.strong_evolution (hκ.trans_le hμ)) hg
    (s := s) ⟨hs₀,hst⟩ k hk
  have hG : cost (fun t => G (s+t)) 0 (T-s) ≤ R := by
    rw [shifted_cost G hst.le]
    exact (cost_mono (Ioo_subset_Ioo_left hs.1.le)
      (hg.mono_measure (Measure.restrict_mono_set _ (Icc_subset_Icc_left ha)))).trans hr
  rw [← at_zero (u := u) P hst.le hj,← at_zero (u := v) Q hst.le hk] at h₂
  rw [← at_zero (u := v) Q hst.le hk] at h₁
  have he := h' (sub_pos.mpr hst) ((sub_le_self _ hs₀).trans hH) hν hμ
    (shifted_mem hs₀ hg) hG Q h₁ (shifted_mem hs₀ hf) P
  have h₃ := error_after ha hs.1.le hst.le hf hg h₂ (sq_nonneg _)
  rw [mul_assoc (H^2+(κ/2)⁻¹),mul_assoc D]
  exact transfer dom (half_pos hκ) hs.2.le hb rfl (congrFun hu) (congrFun hv) p q P Q
    (fun t ht => (he t ht).trans (mul_le_mul_of_nonneg_left h₃ hD))

end SingleControl.Theorems.IntegratedCurl
