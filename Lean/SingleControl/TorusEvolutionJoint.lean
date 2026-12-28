module
public import SingleControl.TorusEvolutionEvaluation
import Planar.Extras.TorusJoint.Topology

/-! # Uniform convergence over compact families of velocities, viscosities and forces -/

@[expose] public noncomputable section
namespace SingleControl.TorusEvolution
open Set MeasureTheory Filter FlowAnalysis ControlFoundations ControlFoundations.Registry
open Planar.Extras.TorusData
open scoped Topology
variable {ν T R : ℝ} {j m : ℕ}

open Planar.PeriodicData
open ControlFoundations.SobolevObservations (H forget)
attribute [local irreducible] TorusSobolev.HasOrder
variable {a b s t : ℝ}

abbrev Parameters (j m : ℕ) (l L T : ℝ) :=
  Strong j × Icc l L × Load (m-1) T

variable {l L : ℝ}

/-- Uniform convergence on the diagonal, with the initial datum and force
in arbitrary independent compact sets and viscosity on the given interval. -/
def Diagonal (j m : ℕ) (l L T : ℝ) (S : ℝ → ℝ → Parameters j m l L T → Strong j) : Prop :=
  ∀ K : Set (Strong j), IsCompact K → ∀ B : Set (Load (m-1) T), IsCompact B →
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T → t-s < δ →
        ∀ x ∈ K, ∀ ν : Icc l L, ∀ f ∈ B,
          hsNorm j (forget j (S t s (x,ν,f)).val - forget j x.val) < ε

theorem diagonal_of_joint {S : ℝ → ℝ → Parameters j m l L T → Strong j}
    (h : Evolves m (fun p => p.2.1.val) Prod.fst (fun p => p.2.2) S) :
    Diagonal j m l L T S := by
  intro K hK B hB ε hε
  let W := fun t s (p : Parameters j m l L T) => (S t s p,p.2)
  have hi : ∀ s ∈ Icc 0 T, ∀ p, W s s p = p := fun s hs p => Prod.ext (h.1 s hs p) rfl
  have hc : ContinuousOn (fun p : ℝ × ℝ × Parameters j m l L T => W p.2.1 p.1 p.2.2)
      (triangle T (Parameters j m l L T)) :=
    h.2.2.prodMk continuous_snd.snd.snd.continuousOn
  obtain ⟨δ,hδ,hu⟩ := Planar.Extras.TorusJoint.compact_diagonal hi hc _
    (hK.prod (isCompact_univ.prod hB)) (ε/period) (div_pos hε period_pos)
  refine ⟨δ,hδ,?_⟩
  intro s t hs hst ht hd x hx ν f hf
  have hu' := hu s t hs hst ht hd (x,ν,f) ⟨hx,mem_univ _,hf⟩
  rw [Prod.dist_eq] at hu'
  rw [hs_dist]
  exact (lt_div_iff₀' period_pos).mp (max_lt_iff.mp hu').1

/-- Periodic part of the free evolution lemma (iii) for every 0 ≤ j ≤ m.
The force may be the total force in the controlled evolution lemma. -/
theorem joint_evolution (hm : 1 ≤ m) (hj : j ≤ m) (hT : 0 < T) (hl : 0 < l) (hL : l ≤ L) :
    ∃ S : ℝ → ℝ → Parameters j m l L T → Strong j,
      Evolves m (fun p => p.2.1.val) Prod.fst (fun p => p.2.2) S ∧ Diagonal j m l L T S := by
  obtain ⟨S,h⟩ := joint (P := Parameters j m l L T) hm hj hT hl hL
    (continuous_subtype_val.comp continuous_snd.fst) (fun p => p.2.1.property)
    continuous_fst continuous_snd.snd
  exact ⟨S,h,diagonal_of_joint h⟩

end SingleControl.TorusEvolution
