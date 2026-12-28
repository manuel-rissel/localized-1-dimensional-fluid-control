module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.Linearised.Torus.Invariants

/-! # The physical order-one periodic velocity space

Use the closed graph of the curl in L² × L². Its first projection is
injective, with range exactly the real, solenoidal, mean-zero H¹ fields.
The graph norm and the physical H¹ norm are compared in both directions.
-/

@[expose] public noncomputable section
namespace Planar.Linearised.Periodic.H1

open Set MeasureTheory Filter FlowAnalysis ControlFoundations ControlFoundations.Registry
open Planar.Extras.TorusCurl
open scoped Topology ComplexConjugate
set_option maxHeartbeats 1200000

theorem scalar0_iff (w : Scalar) : Scalar0 (encode w) ↔ average w = 0 := by
  have he : mean (encode w) 0 = (average w : ℂ) := by
    rw [average_eq, ← integral_complex_ofReal]
    exact integral_congr_ae (encode_zero w)
  constructor
  · intro h
    rw [h.2.2, Pi.zero_apply] at he
    exact Complex.ofReal_eq_zero.mp he.symm
  · intro h
    refine ⟨encode_real w,encode_one w,?_⟩
    funext i
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · rw [he,h,Complex.ofReal_zero,Pi.zero_apply]
    · simp [mean,encode_one]

theorem encode_norm (w : Scalar) : ‖encode w‖ = ‖w‖ := by
  have he : ‖encode w 0‖ = ‖w‖ := by
    rw [Lp.norm_def,Lp.norm_def]
    congr 1
    apply eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _)
    filter_upwards [encode_zero w] with q hq
    rw [hq,Complex.norm_real]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [PiLp.norm_sq_eq_of_L2,Fin.sum_univ_two,he,encode_one]
  simp

theorem encode_injective : Function.Injective encode := by
  intro w z he
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  rw [← encode_norm,map_sub,he,sub_self,norm_zero]

theorem encode_surjective {v : L2} (hv : Scalar0 v) : ∃ w : Scalar, encode w = v := by
  let w : Scalar := Complex.reCLM.compLp (v 0)
  refine ⟨w,?_⟩
  ext1 i
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · apply Lp.ext
    filter_upwards [encode_zero w, Complex.reCLM.coeFn_compLp (v 0), hv.1 0] with q hq hr hc
    change w q = (v 0 q).re at hr
    rw [hq,hr,Complex.conj_eq_iff_re.mp hc]
  · rw [encode_one,hv.2.1]

def residual : L2 × Scalar →L[ℝ] L2 × ℝ :=
  let fst := ContinuousLinearMap.fst ℝ L2 Scalar
  let snd := ContinuousLinearMap.snd ℝ L2 Scalar
  (fst - (K.comp encode).comp snd).prod (average.comp snd)

def space : Submodule ℝ (L2 × Scalar) := residual.toLinearMap.ker

abbrev State := ↥space

instance : CompleteSpace State :=
  IsClosed.completeSpace_coe (hs := residual.isClosed_ker)

def field : State →L[ℝ] L2 := (ContinuousLinearMap.fst ℝ L2 Scalar).comp space.subtypeL

def curl : State →L[ℝ] Scalar := (ContinuousLinearMap.snd ℝ L2 Scalar).comp space.subtypeL

theorem mem_iff (p : L2 × Scalar) :
    p ∈ space ↔ p.1 = K (encode p.2) ∧ average p.2 = 0 := by
  change (p.1 - K (encode p.2), average p.2) = (0,0) ↔ _
  rw [Prod.mk.injEq,sub_eq_zero]

theorem field_eq (u : State) : field u = K (encode (curl u)) := ((mem_iff _).mp u.property).1

theorem average_curl (u : State) : average (curl u) = 0 := ((mem_iff _).mp u.property).2

theorem curl_injective : Function.Injective curl := by
  intro u v he
  apply Subtype.ext
  exact Prod.ext (show field u = field v by rw [field_eq,field_eq,he]) he

theorem scalar0 (u : State) : Scalar0 (encode (curl u)) :=
  (scalar0_iff _).mpr (average_curl u)

theorem isCurl (u : State) : IsCurl (field u) (encode (curl u)) := by
  rw [field_eq]
  exact (isCurl_iff _ _).mpr ⟨scalar0 u,curl_K (scalar0 u)⟩

theorem physical (u : State) :
    Velocity (field u) ∧ mean (field u) = 0 ∧ MemHs 1 (field u) := by
  rw [field_eq]
  exact ⟨K_velocity (encode_real _),K_mean _,(K_bound (scalar0 u) (SobolevNorm.memHs_zero _)).1⟩

theorem field_injective : Function.Injective field := by
  intro u v he
  apply curl_injective
  apply encode_injective
  have h := isCurl v
  rw [← he] at h
  exact (existsUnique_curl (physical u).1 (physical u).2.2).unique (isCurl u) h

theorem range_iff (v : L2) :
    (∃! u : State, field u = v) ↔ Velocity v ∧ mean v = 0 ∧ MemHs 1 v := by
  constructor
  · rintro ⟨u,rfl,_⟩
    exact physical u
  · rintro ⟨hv,hm,hs⟩
    obtain ⟨z,hz,_⟩ := existsUnique_curl hv hs
    obtain ⟨w,rfl⟩ := encode_surjective hz.1
    let u : State := ⟨(v,w),(mem_iff _).mpr
      ⟨((reconstruct hv hz).1 hm).symm,(scalar0_iff _).mp hz.1⟩⟩
    exact ⟨u,rfl,fun _ he => field_injective he⟩

theorem energy (u : State) :
    hsNorm 1 (field u) ^ 2 = (period * ‖field u‖) ^ 2 + (period * ‖curl u‖) ^ 2 := by
  have h := (physical u).2.2
  rw [field_eq] at h ⊢
  simpa only [ordinaryL2Norm,encode_norm] using gradient_identity (scalar0 u) h

theorem hs_nonneg (u : State) : 0 ≤ hsNorm 1 (field u) :=
  mul_nonneg period_pos.le (Real.sqrt_nonneg _)

theorem norm_equivalence (u : State) :
    period * ‖u‖ ≤ hsNorm 1 (field u) ∧ hsNorm 1 (field u) ≤ 2 * period * ‖u‖ := by
  have hp := period_pos
  have he := energy u
  have h1 : ‖u‖ = max ‖field u‖ ‖curl u‖ := rfl
  have h2 : (period * ‖field u‖)^2 ≤ (period * ‖u‖)^2 :=
    pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (h1 ▸ le_max_left _ _) hp.le) _
  have h3 : (period * ‖curl u‖)^2 ≤ (period * ‖u‖)^2 :=
    pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (h1 ▸ le_max_right _ _) hp.le) _
  constructor
  · apply (sq_le_sq₀ (by positivity) (hs_nonneg u)).mp
    rw [he,h1]
    rcases le_total ‖field u‖ ‖curl u‖ with h | h
    · rw [max_eq_right h]
      exact le_add_of_nonneg_left (sq_nonneg _)
    · rw [max_eq_left h]
      exact le_add_of_nonneg_right (sq_nonneg _)
  · apply (sq_le_sq₀ (hs_nonneg u) (by positivity)).mp
    rw [mul_assoc,mul_pow (2:ℝ)]
    linarith only [he,h2,h3,sq_nonneg (period * ‖u‖)]

end Planar.Linearised.Periodic.H1
