module

public import Planar.DiskControl.Annulus

/-! # Circular velocities in the vorticity representation -/

@[expose] public noncomputable section
namespace Planar.Interior.DiskControl
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane}
set_option maxHeartbeats 1500000

open Shifts
variable {o : Plane} {R : ℝ} {p f g : Plane → ℝ} {dom : Domain Ω Γ}
local notation "μ" => volume.restrict Ω
open Passage
open WallEvolution (state)
variable {U V Z P Q : Data Ω}

/-- Use the same stream to specify both the smooth velocity and its curl. -/
def Swirl (dom : Domain Ω Γ) (o : Plane) (D : Data Ω) : Prop :=
  D ∈ valid dom ∧ ∃ p : Plane → ℝ, Radial o p ∧ (∀ x ∈ frontier Ω, p x = 0) ∧
    ⇑D.1 =ᵐ[μ] planarLap p

def Quiet (U V : Data Ω) : Prop := U.2.2.1 V.1 = 0

theorem Swirl.quiet (hu : Swirl dom o U) (hv : Swirl dom o V) : Quiet U V := by
  obtain ⟨⟨q,rfl⟩,p,hp,_,hu⟩ := hu
  obtain ⟨_,r,hr,hz,hv⟩ := hv
  have he : EqOn (representative Ω q) (planarLap p) Ω :=
    Measure.eqOn_open_of_ae_eq ((representative_represents q).2.2.2.trans hu) dom.isOpen
      (representative_represents q).1.continuous.continuousOn
      hp.laplacian.smooth.continuous.continuousOn
  change coupling dom q V.1 = 0
  apply Lp.ext
  filter_upwards [coupling_ae dom q V.1,laplace_reconstruction dom hr.smooth hz hv,
    ae_restrict_mem dom.isOpen.measurableSet,Lp.coeFn_zero ℝ 2 μ] with x hc he' hx h0
  have hg : representative Ω q =ᶠ[𝓝 x] planarLap p :=
    he.eventuallyEq_of_mem (dom.isOpen.mem_nhds hx)
  rw [hc,hg.fderiv_eq,he',Function.comp_apply,← SmoothTrace.field_eq]
  rw [h0]
  exact hr.cancel hp.laplacian x

theorem Quiet.mix (a : ℝ) (h₁ : Quiet U P) (h₂ : Quiet V P)
    (h₃ : Quiet U Q) (h₄ : Quiet V Q) : Quiet (U - a • V) (P - a • Q) := by
  unfold Quiet at *
  simp only [Prod.fst_sub,Prod.snd_sub,Prod.smul_snd,Prod.smul_fst,
    sub_apply,smul_apply,map_sub,map_smul,h₁,h₂,h₃,h₄,smul_zero,sub_zero]

theorem Quiet.drift (h₁ : Quiet U U) (h₂ : Quiet U V) (h₃ : Quiet V U)
    (h₄ : Quiet V V) (he : U.2.2.2 = V.1) (a b ν : ℝ) :
    drift ν (a • U + b • V) - (ν*a) • V.1 = (ν*b) • V.2.2.2 := by
  unfold Quiet at *
  simp only [Passage.drift,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    add_apply,smul_apply,map_add,map_smul,h₁,h₂,h₃,h₄,smul_zero,add_zero,sub_zero,
    he,smul_add,smul_smul,add_sub_cancel_left]

def datum (dom : Domain Ω Γ) (hf : ContDiff ℝ ∞ f) (hs : tsupport f ⊆ Ω) : Data Ω :=
  pack dom (test dom hf hs)

theorem datum_ae (dom : Domain Ω Γ) (hf : ContDiff ℝ ∞ f) (hs : tsupport f ⊆ Ω) :
    ⇑(datum dom hf hs).1 =ᵐ[μ] f := value_ae dom hf.continuous

theorem datum_lap (dom : Domain Ω Γ) (hf : ContDiff ℝ ∞ f) (hs : tsupport f ⊆ Ω) :
    ⇑(datum dom hf hs).2.2.2 =ᵐ[μ] planarLap f := by
  have h := lap_ae (test dom hf hs)
  rw [test_rep] at h
  exact h

theorem swirl_of_field (dom : Domain Ω Γ) (hp : Radial o p)
    (hz : ∀ x ∈ frontier Ω, p x = 0) (hi : tsupport (planarLap p) ⊆ Ω) :
    Swirl dom o (datum dom hp.laplacian.smooth hi) :=
  ⟨pack_valid dom _,p,hp,hz,datum_ae dom _ hi⟩

end Planar.Interior.DiskControl
