module
public import SingleControl.JointWallScaleDrive

import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Lifting simultaneous steering from unit to arbitrary positive viscosity -/
@[expose] public noncomputable section
namespace SingleControl.JointWall
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar.ArcControl SingleControl.Reset SingleControl.Injection
open SingleControl.Cone.Rough SingleControl.Wall
open scoped Topology ContDiff
set_option maxHeartbeats 500000

variable {Ω Γ : Set Plane} {a b t d T η ε : ℝ} {c : Arcs Ω Γ} {m : Densities c}
  {α β φ : ℝ → ℝ} {dom : Domain Ω Γ} {Y : H Ω} {K : Type} [TopologicalSpace K]


variable {F U : ℝ → H Ω} {x : Solenoidal Ω} {q z : Scalar Ω}


open scoped InnerProductSpace
variable {ν : ℝ} {A : K → ℝ → ℝ}


variable {P : Set (Data Ω T)} {D : Set (H Ω × (ℝ → H Ω))}


def reducedInput (ν : ℝ) (d : H Ω × (ℝ → H Ω)) : H Ω × (ℝ → H Ω) :=
  (ν⁻¹ • d.1,reduced ν d.2)

theorem reduced_cover (hν : 0 < ν) (hT : 0 < T) (hc : IsCompact P) (hD : Covers P D) :
    ∃ P' : Set (Data Ω (ν*T)), IsCompact P' ∧ Covers P' (reducedInput ν '' D) := by
  obtain ⟨R,hR⟩ := reduced_drive Ω hν hT
  let S := fun p : Data Ω T => (ν⁻¹ • p.1,R p.2)
  have hs : Continuous S :=
    (continuous_fst.const_smul ν⁻¹).prodMk (R.continuous.comp continuous_snd)
  refine ⟨_,hc.image hs,?_⟩
  rintro _ ⟨d,hd,rfl⟩
  obtain ⟨p,hp,hx,hf⟩ := hD _ hd
  refine ⟨_,mem_image_of_mem S hp,?_,hR _ _ hf⟩
  change ν⁻¹ • p.1.val = ν⁻¹ • d.1
  rw [hx]

theorem physical_steer (hν : 0 < ν) (hT : 0 < T) (V : C(K,X Ω))
    (h : Steer m φ 1 (ν*T) (ν*b) η (reducedInput ν '' D) (ν⁻¹ • V) (ε/ν)) :
    Steer m φ ν T b η D V ε := by
  obtain ⟨A,hA,γ,hγ,h⟩ := h
  refine ⟨_,amplitude_family hν hA,ν*γ,(lt_div_iff₀' hν).mp hγ,?_⟩
  intro d hd
  obtain ⟨U,hU,hclose⟩ := h _ (mem_image_of_mem (reducedInput ν) hd)
  refine ⟨ν • U,fun k => physical_ends hν hT (hU k),?_⟩
  intro k
  have he := mul_le_mul_of_nonneg_left (hclose k) hν.le
  rw [← norm_smul_of_nonneg hν.le,smul_sub,ContinuousMap.smul_apply,
    smul_inv_smul₀ hν.ne'] at he
  exact he

theorem physical_steer_tests (hν : 0 < ν) (hT : 0 < T)
    (h : SteerTests dom m φ 1 (ν*T) (ν*b) η (reducedInput ν '' D)) :
    SteerTests dom m φ ν T b η D := by
  intro W hW ε he
  have : CompactSpace W := isCompact_iff_compactSpace.mp hW.1
  exact physical_steer hν hT _ (h.compact _ (div_pos he hν))

theorem LocalTraces.viscosity (h : LocalTraces dom c Y φ) (hm : Elementary dom c Y φ)
    (hY : ProfileLift m Y) (hφ : Inlet.Trace c φ) (hne : ∃ z, φ z ≠ 0)
    (hν : 0 < ν) (hb : 0 ≤ b) (hbt : b < T) (hc : IsCompact P) (hD : Covers P D)
    (hη : 0 < η) : SteerTests dom m φ ν T b η D := by
  have hT := hb.trans_lt hbt
  obtain ⟨P',hc',hD'⟩ := reduced_cover hν hT hc hD
  exact physical_steer_tests hν hT (h.steer_tests hm hY hφ hne
    (mul_nonneg hν.le hb) (mul_lt_mul_of_pos_left hbt hν) hc' hD' hη)

end SingleControl.JointWall
