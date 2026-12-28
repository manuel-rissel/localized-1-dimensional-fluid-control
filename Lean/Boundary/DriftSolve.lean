module

public import Boundary.HeatSolve
public import Boundary.HeatDifference
public import Boundary.WeightedVolterra
public import Boundary.BalanceEquation

/-!
# Dirichlet evolution with an integrable drift bound

Freeze the transported scalar in the flux and solve the heat equation.
In the difference of two such solutions the prescribed force cancels.
The Volterra weight is the squared operator norm of the drift divided
by the diffusivity, so no smallness or uniform bound in time is needed.
-/

@[expose] public noncomputable section
namespace LocalizedBoundary
open Spatial Set MeasureTheory
open scoped InnerProductSpace

variable {Ω Γ : Set Plane} {S : ℝ}
local notation "τ" => volume.restrict (Icc (0:ℝ) S)

private theorem frozen_mem {D : ℝ → Scalar Ω →L[ℝ] H Ω} (hm : MemLp D 2 τ)
    (hS : 0 < S) (u : C(Icc (0:ℝ) S, Scalar Ω)) :
    MemLp (fun s => D s (u (projIcc 0 S hS.le s))) 2 τ := by
  have hc : Continuous (fun p : (Scalar Ω →L[ℝ] H Ω) × Scalar Ω => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  refine hm.of_le_mul (c := ‖u‖) (hc.comp_aestronglyMeasurable
    (hm.aestronglyMeasurable.prodMk (u.continuous.comp continuous_projIcc).aestronglyMeasurable)) ?_
  filter_upwards with s
  exact ((D s).le_opNorm _).trans
    ((mul_le_mul_of_nonneg_left (u.norm_coe_le_norm _) (norm_nonneg _)).trans_eq (mul_comm _ _))

theorem Domain.drift_heat (h : Domain Ω Γ) {κ : ℝ} (hk : 0 < κ) (hS : 0 < S)
    (W : ℝ → H Ω) (hw : MemLp W 2 τ)
    (D : ℝ → Scalar Ω →L[ℝ] H Ω) (hm : MemLp D 2 τ) (x : Scalar Ω) :
    ∃ J : ℝ → H Ω, MemLp J 2 τ ∧ ∃ p : HeatPath κ S x J,
      ∀ s ∈ Icc 0 S, J s = D s (p.z s) + W s := by
  let J (u : C(Icc (0:ℝ) S,Scalar Ω)) (s : ℝ) := D s (u (projIcc 0 S hS.le s)) + W s
  have hj (u) : MemLp (J u) 2 τ := (frozen_mem hm hS u).add hw
  let p (u) := Classical.choice (h.heat hk hS x (J u) (hj u))
  let f (u) : C(Icc (0:ℝ) S,Scalar Ω) :=
    ⟨fun t => (p u).z t, continuousOn_iff_continuous_domRestrict.mp (p u).continuous⟩
  let g (s : ℝ) := κ⁻¹ * ‖D s‖^2
  have hg : IntegrableOn g (Icc 0 S) :=
    (hm.integrable_norm_pow (by norm_num)).const_mul _
  have hn (s : ℝ) : 0 ≤ g s := mul_nonneg (inv_nonneg.mpr hk.le) (sq_nonneg _)
  suffices ∃ u, f u = u by
    obtain ⟨u,hu⟩ := this
    refine ⟨J u,hj u,p u,?_⟩
    intro s hs
    have he : (p u).z s = u ⟨s,hs⟩ := DFunLike.congr_fun hu ⟨s,hs⟩
    unfold J
    rw [he, projIcc_of_mem hS.le hs]
  apply weighted_fixed hS f g hg hn
  intro u v t
  refine ((p u).difference (p v) hk (hj u) (hj v) t.val t.property).trans ?_
  have sub : Ioc (0:ℝ) t.val ⊆ Icc 0 S :=
    Ioc_subset_Icc_self.trans (Icc_subset_Icc_right t.property.2)
  have hi : IntegrableOn (fun s => ‖J u s - J v s‖^2) (Icc 0 S) :=
    ((hj u).sub (hj v)).integrable_norm_pow (by norm_num)
  have hc := ((u.continuous.comp (continuous_projIcc (h := hS.le))).sub
    (v.continuous.comp (continuous_projIcc (h := hS.le)))).norm.pow 2
  rw [← integral_const_mul]
  refine setIntegral_mono_on ((hi.mono_set sub).const_mul _)
    ((hg.mul_continuousOn hc.continuousOn isCompact_Icc).mono_set sub) measurableSet_Ioc ?_
  intro s _
  simp only [J, g, add_sub_add_right_eq_sub, ← map_sub, mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) ((D s).le_opNorm _) 2) (inv_nonneg.mpr hk.le)

/-- Solve in fast time for the given physical force and prescribed drift. -/
theorem Domain.drift_solution (h : Domain Ω Γ) {ν S δ b : ℝ}
    (hν : 0 < ν) (hS : 0 < S) (hδ : 0 < δ) (F : ℝ → H Ω)
    (hf : MemLp (fun t => F (fastTime b S δ t)) 2 (volume.restrict (Icc 0 S)))
    (D : ℝ → Scalar Ω →L[ℝ] H Ω) (hm : MemLp D 2 (volume.restrict (Icc 0 S)))
    (hd : ∀ᵐ t ∂volume.restrict (Icc (0:ℝ) S), DriftMultiplier (D t)) (x : Scalar Ω) :
    ∃ z G, WeakDirichlet ν b S δ F D z G ∧ z 0 = x := by
  let W (s : ℝ) := δ • turnField Ω (F (fastTime b S δ s))
  have hw : MemLp W 2 (volume.restrict (Icc 0 S)) :=
    ((turnField Ω).comp_memLp' hf).const_smul δ
  obtain ⟨J,hj,p,hp⟩ := h.drift_heat (mul_pos hδ hν) hS W hw D hm x
  refine ⟨p.z,p.G,⟨p.continuous,p.gradient,p.dissipation,hd,hm,?_⟩,p.initial⟩
  intro q t ht
  have hi : IntervalIntegrable (fun s => J s - (δ*ν) • p.G s) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      (IntegrableOn.mono_set ((hj.sub (p.dissipation.const_smul (δ*ν))).integrable
        (by norm_num)) (Icc_subset_Icc_right ht.2))
  rw [p.equation q t ht]
  refine ((innerSL ℝ (testGrad Ω q)).intervalIntegral_comp_comm hi).symm.trans ?_
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le ht.1]
  intro s hs
  dsimp only [innerSL_apply_apply]
  rw [hp s (Icc_subset_Icc_right ht.2 hs), inner_sub_right, inner_add_right,
    real_inner_smul_right]
  rw [real_inner_smul_right, pairing_turnField, mul_neg]
  ring

end LocalizedBoundary
