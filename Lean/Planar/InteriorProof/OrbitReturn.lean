module

public import Planar.InteriorProof.VariationError

/-! # Periodic return on the closed space of universal directions -/

@[expose] public noncomputable section
namespace Planar.Interior.Passage
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane}
set_option maxHeartbeats 1500000

open Seed
open scoped Real
variable {s S : ℝ} {Y : Motion Ω} {dom : Domain Ω Γ} {w : X Ω}

theorem variation_response (hy : Unforced dom Y) (hs : SteadyDifference Y s) (S : ℝ) :
    Response dom Y s S (reconstruction dom.curl_bijective (Y.q 0).1)
      (reconstruction dom.curl_bijective (Y.q (S-s)).1 +
        (S-s) • reconstruction dom.curl_bijective (Y.r S)) := by
  intro ε hε
  have hc : Continuous (fun h => (S-s) • average Y h S) :=
    (continuous_const (y := S-s)).smul
      ((average_continuous Y).comp (continuous_id.prodMk continuous_const))
  have he : ∀ᶠ h : ℝ in 𝓝 0, dist ((S-s) • average Y h S) ((S-s) • Y.r S) < ε := by
    simpa only [average_zero] using (Metric.tendsto_nhds.mp
      (hc.continuousAt (x := 0)).tendsto ε hε)
  obtain ⟨h,⟨he',hr⟩,hh⟩ := (((he.and (error_small Y s S hε)).filter_mono
    (nhdsWithin_le_nhds (s := {(0:ℝ)}ᶜ))).and eventually_mem_nhdsWithin).exists
  have hh' : h ≠ 0 := hh
  refine ⟨variation Y s h,?_,?_,?_⟩
  · intro t ht
    exact ⟨variation_valid hy s h t,by rw [variation_error hy hs hh']; exact hr _ ht⟩
  · rw [curl_reconstruction]
    change dist ((Y.q (s-s)).1 + (s-s) • (h⁻¹ • ((Y.q (s+h)).1 - (Y.q s).1))) _ ≤ _
    rw [sub_self,zero_smul,add_zero,dist_self]
    exact hε.le
  · rw [map_add,map_smul,curl_reconstruction,curl_reconstruction]
    change dist ((Y.q (S-s)).1 + (S-s) • (h⁻¹ • ((Y.q (S+h)).1 - (Y.q S).1))) _ ≤ _
    rw [average_eq Y hh',dist_add_left]
    exact he'.le

theorem variation_return (hS : 0 < S) (hy : Unforced dom Y) (hp : Rich dom Y S)
    (h₀ : Available dom (universal w) Y 0) (h₁ : Available dom (universal w) Y S)
    (hst : s ∈ Icc 0 S) (hs : SteadyDifference Y s) :
    reconstruction dom.curl_bijective (Y.q (S-s)).1 +
      (S-s) • reconstruction dom.curl_bijective (Y.r S) ∈ universal w := by
  have hD : reconstruction dom.curl_bijective (0 : Data Ω).1 ∈ universal w := by
    change reconstruction dom.curl_bijective 0 ∈ universal w
    rw [map_zero]
    exact (universal w).zero_mem
  have he : Euler dom Y 0 0 S := by
    intro t _
    refine ⟨(hy _).1,?_⟩
    change Y.r t = 0 - selfAdvection (Y.q t)
    rw [zero_sub,(hy _).2]
  exact transport_return hS hst (valid dom).zero_mem hD h₀ h₁ he hp h₀
    (variation_response hy hs S)

theorem shift_return (hS : 0 < S) (hy : Unforced dom Y) (hp : Rich dom Y S)
    (h₀ : Available dom (universal w) Y 0) (h₁ : Available dom (universal w) Y S)
    (hst : s ∈ Icc 0 S) (hs : SteadyDifference Y s) :
    Available dom (universal w) Y (S-s) := by
  have ht := variation_return hS hy hp h₀ h₁ ⟨le_rfl,hS.le⟩ (steady_zero Y)
  rw [sub_zero] at ht
  have hv : reconstruction dom.curl_bijective (Y.r S) ∈ universal w := by
    have h := (universal w).smul_mem S⁻¹ ((universal w).sub_mem ht h₁)
    rwa [add_sub_cancel_left,inv_smul_smul₀ hS.ne'] at h
  have he := (universal w).sub_mem (variation_return hS hy hp h₀ h₁ hst hs)
    ((universal w).smul_mem (S-s) hv)
  rw [add_sub_cancel_right] at he
  exact he

/-- The interval of steady differences around the half-turn suffices
to move from any accessible phase to every phase. -/
theorem periodic_shifts {U : ℝ → X Ω} (hU : Function.Periodic U (2*π))
    {δ : ℝ} (hδ : 0 < δ)
    (step : ∀ t s, U t ∈ universal w → |s-π| < δ → U (t-s) ∈ universal w)
    (h₀ : U 0 ∈ universal w) : ∀ t, U t ∈ universal w := by
  have short (t a : ℝ) (ht : U t ∈ universal w) (ha : |a| < δ) : U (t+a) ∈ universal w := by
    have h := step (t-π) (π-a) (step t π ht (by simpa)) (by simpa [sub_sub_cancel_left])
    rw [show t-π-(π-a) = t+a-(2*π) by ring,hU.sub_eq] at h
    exact h
  intro t
  obtain ⟨n,hn⟩ := exists_nat_gt (|t|/δ)
  have hn' : (0:ℝ) < n := (div_nonneg (abs_nonneg _) hδ.le).trans_lt hn
  have ha : |t/n| < δ := by
    rw [abs_div,abs_of_pos hn',div_lt_iff₀ hn',mul_comm]
    exact (div_lt_iff₀ hδ).mp hn
  have hi (m : ℕ) : U ((m:ℝ)*(t/n)) ∈ universal w := by
    induction m with
    | zero => simpa
    | succ m ih => rw [Nat.cast_succ,add_mul,one_mul]; exact short _ _ ih ha
  simpa [mul_div_cancel₀ _ hn'.ne'] using hi n

theorem orbit_return {U : ℝ → X Ω} (hU : Function.Periodic U (2*π))
    (hy : Unforced dom Y) (hcurl : ∀ t, (Y.q t).1 = curl Ω (U t))
    (hp : ∀ t, Rich dom (Y.shift t) (2*π))
    (hd : ∃ δ : ℝ, 0 < δ ∧ δ < π ∧ ∀ s : ℝ, |s-π| < δ → SteadyDifference Y s)
    (h₀ : U 0 ∈ universal w) : ∀ t, U t ∈ universal w := by
  obtain ⟨δ,hδ,hπ,hd⟩ := hd
  refine periodic_shifts hU hδ ?_ h₀
  intro t s ht hs
  have hi (r) : Available dom (universal w) (Y.shift t) r ↔ U (t+r) ∈ universal w := by
    change reconstruction dom.curl_bijective (Y.q (t+r)).1 ∈ universal w ↔ _
    rw [hcurl,reconstruction_curl]
  have hrs : s ∈ Icc 0 (2*π) := by
    rw [abs_lt] at hs
    constructor <;> linarith
  have he := (hi _).mp (shift_return (by positivity) (hy.shift t) (hp t)
    ((hi 0).mpr (by simpa)) ((hi _).mpr (by rw [hU]; exact ht))
    hrs ((hd _ hs).shift t))
  rwa [show t+(2*π-s) = t-s+2*π by ring,hU] at he

end Planar.Interior.Passage
