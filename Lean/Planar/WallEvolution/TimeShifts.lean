module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.WallEvolution.Forcing
public import Planar.InteriorProof.VariationError

/-! # Time shifts with a constant Euler force -/

@[expose] public noncomputable section
namespace Planar.Interior.WallEvolution
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane}
set_option maxHeartbeats 1500000

open Passage
variable {dom : Domain Ω Γ} {Y P Q : Motion Ω} {s t a b S ε δ : ℝ}
  {v u z w : X Ω} {D V W : Data Ω} {E : Submodule ℝ (X Ω)}

/-- The Euler equation with the same force at every real time. -/
def Entire (dom : Domain Ω Γ) (Y : Motion Ω) (D : Data Ω) : Prop :=
  ∀ t, Y.q t ∈ valid dom ∧ Y.r t = D.1 - selfAdvection (Y.q t)

theorem Entire.shift (h : Entire dom Y D) (t : ℝ) : Entire dom (Y.shift t) D :=
  fun r => h (t+r)

theorem Entire.variation (h : Entire dom Y D) (s b t : ℝ) :
    (Passage.variation Y s b).q t ∈ valid dom :=
  (valid dom).add_mem (h _).1 ((valid dom).smul_mem _ ((valid dom).smul_mem _
    ((valid dom).sub_mem (h _).1 (h _).1)))

theorem shift_defect (hy : Entire dom Y D) (hs : SteadyDifference Y s) (t : ℝ) :
    defect 0 (Y.q t) (Y.q (t-s)) (Y.r (t-s)) = Y.r t - (D.1+D.1) := by
  have he := hs t
  rw [selfAdvection_sub] at he
  rw [defect_zero,(hy _).2,(hy t).2,← sub_eq_zero.mp he]
  abel

theorem forced_error (hy : Entire dom Y D) (hs : SteadyDifference Y s)
    (hb : b ≠ 0) (t : ℝ) :
    defect 0 (Y.q t) ((variation Y s b).q t) ((variation Y s b).r t) + (D+D).1 =
      errorAt Y s b t := by
  let Q := b⁻¹ • (Y.q (t+b) - Y.q t)
  let r := b⁻¹ • (Y.r (t+b) - Y.r t)
  have he : Y.r (t+b) - Y.r t = -selfAdvection (Y.q (t+b)) - -selfAdvection (Y.q t) := by
    rw [(hy _).2,(hy t).2]
    abel
  have hr : defect 0 (Y.q t) Q r = (Y.q (t+b) - Y.q t).2.2.1 (average Y b t) := by
    unfold Q r
    rw [hom_smul,he,difference_equation,← average_eq Y hb]
    exact (map_smul (Y.q (t+b)-Y.q t).2.2.1 b⁻¹ ((Y.q (t+b)).1 - (Y.q t).1)).symm
  have he' (P : Data Ω) (d e : Scalar Ω) :
      defect 0 (Y.q t) P (d+e) = defect 0 (Y.q t) P d - e := by
    rw [defect_zero,defect_zero,sub_add_eq_sub_sub]
  change defect 0 (Y.q t) (Y.q (t-s) + (t-s) • Q) (Y.r (t-s) + ((t-s) • r +
    b⁻¹ • ((Y.q (t+b)).1 - (Y.q t).1))) + (D.1+D.1) = _
  rw [average_eq Y hb,← add_assoc (Y.r (t-s)),he',defect_add_smul,shift_defect hy hs,hr,errorAt]
  abel

/-- A finite-difference version of the time derivative in Lemma 4.4.
It uses a constant source 2D. -/
theorem forced_variation (hy : Entire dom Y D) (hr : Preserves dom Y S E)
    (hp : Rich dom Y S) (hc : IsClosed (E : Set (X Ω))) (hs : s ∈ Icc 0 S)
    (hd : D ∈ valid dom) (he : state dom D ∈ E) (h₀ : state dom (Y.q 0) ∈ E)
    (hshift : SteadyDifference Y s) :
    state dom (Y.q (S-s)) + (S-s) • reconstruction dom.curl_bijective (Y.r S) ∈ E := by
  have he' : state dom (D+D) ∈ E := by
    unfold state at *
    rw [Prod.fst_add,map_add]
    exact E.add_mem he he
  apply forced_return hp hr hc hs ((valid dom).add_mem hd hd) he'
  intro ε hε
  have hcont : Continuous (fun b => (S-s) • average Y b S) :=
    (continuous_const (y := S-s)).smul
      ((average_continuous Y).comp (continuous_id.prodMk continuous_const))
  have hn : ∀ᶠ b : ℝ in 𝓝 0, dist ((S-s) • average Y b S) ((S-s) • Y.r S) < ε := by
    simpa only [average_zero] using (Metric.tendsto_nhds.mp
      (hcont.continuousAt (x := 0)).tendsto ε hε)
  obtain ⟨b,⟨he',hr'⟩,hb⟩ := (((hn.and (error_small Y s S hε)).filter_mono
    (nhdsWithin_le_nhds (s := {(0:ℝ)}ᶜ))).and eventually_mem_nhdsWithin).exists
  have hb' : b ≠ 0 := hb
  refine ⟨variation Y s b,?_,fun t ht => ⟨hy.variation _ _ _,?_⟩,?_⟩
  · change state dom (Y.q (s-s) + (s-s) • _) ∈ E
    rw [state_linear,sub_self,zero_smul,add_zero]
    exact h₀
  · rw [forced_error hy hshift hb']
    exact hr' _ ht
  · rw [map_add,map_smul,curl_state,curl_reconstruction]
    change dist ((Y.q (S-s)).1 + (S-s) • (b⁻¹ • ((Y.q (S+b)).1 - (Y.q S).1))) _ ≤ _
    rw [average_eq Y hb',dist_add_left]
    exact he'.le

/-- Any open interval of permitted shifts generates a complete period. -/
theorem cover_period {Z : Type*} {U : ℝ → Z} {p : Z → Prop}
    (hS : 0 < S) (hu : Function.Periodic U S) (hab : a < b)
    (step : ∀ t s, p (U t) → s ∈ Ioo a b → p (U (t-s)))
    (h₀ : p (U 0)) (t : ℝ) : p (U t) := by
  obtain ⟨n,hn⟩ := exists_nat_gt (S/(b-a))
  have hn' := (div_pos hS (sub_pos.mpr hab)).trans hn
  have hl := (div_lt_iff₀ (sub_pos.mpr hab)).mp hn
  obtain ⟨k,⟨h₁,h₂⟩,_⟩ := existsUnique_sub_zsmul_mem_Ioc hS (-t) (n*a)
  let s := (-t - k • S)/n
  have hs : s ∈ Ioo a b := by
    unfold s
    rw [mem_Ioo,lt_div_iff₀ hn',div_lt_iff₀ hn']
    constructor <;> nlinarith
  have hi (m : ℕ) : p (U (0-m*s)) := by
    induction m with
    | zero => simpa only [Nat.cast_zero,zero_mul,sub_zero]
    | succ m ih =>
      rw [Nat.cast_succ,add_mul,one_mul,← sub_sub]
      exact step _ _ ih hs
  have he : 0-n*s = t+k • S := by
    rw [show (n:ℝ)*s = -t - k • S from mul_div_cancel₀ _ hn'.ne']
    abel
  have ht := hi n
  rwa [he,hu.zsmul k] at ht

theorem single_shift (hy : Entire dom Y D) (hr : Preserves dom Y S E)
    (hp : Rich dom Y S) (hc : IsClosed (E : Set (X Ω))) (hS : 0 < S)
    (hd : D ∈ valid dom) (he : state dom D ∈ E) (h₀ : state dom (Y.q 0) ∈ E)
    (h₁ : state dom (Y.q S) ∈ E) (hs : s ∈ Icc 0 S) (hshift : SteadyDifference Y s) :
    state dom (Y.q (S-s)) ∈ E := by
  have h := forced_variation hy hr hp hc (left_mem_Icc.mpr hS.le) hd he h₀ (steady_zero Y)
  rw [sub_zero] at h
  have hv : reconstruction dom.curl_bijective (Y.r S) ∈ E := by
    have h' := E.smul_mem S⁻¹ (E.sub_mem h h₁)
    rwa [add_sub_cancel_left,inv_smul_smul₀ hS.ne'] at h'
  have hh := E.sub_mem (forced_variation hy hr hp hc hs hd he h₀ hshift) (E.smul_mem (S-s) hv)
  rwa [add_sub_cancel_right] at hh

end Planar.Interior.WallEvolution
