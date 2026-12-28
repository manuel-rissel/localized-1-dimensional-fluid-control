module
public import SingleControl.FreeEvolutionEnergy
import Mathlib.Tactic.Positivity

/-! # The velocity solution map for arbitrary energy data -/

@[expose] public noncomputable section
namespace SingleControl.FreeEvolution
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace
open Planar.FreeControl
open SingleControl.Reset (Drive)
variable {Ω Γ : Set Plane} {ν T R d s t b l L K : ℝ}
  {x y : H Ω} {F G : ℝ → H Ω}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)

abbrev Energy (Ω : Set Plane) := ↥(Solenoidal Ω)
abbrev Velocities (Ω : Set Plane) (T : ℝ) := TorusEvolution.Path (X Ω) 0 T
abbrev Inputs (Ω : Set Plane) (E : Type) (T : ℝ) := E × Drive Ω T
abbrev History (E : Type) [TopologicalSpace E] (T : ℝ) := C(Icc (0:ℝ) T,E)

/-- The force is not projected, the initial velocity has only finite
kinetic energy. Continuity holds for both norms in the energy class. -/
theorem energy_paths (dom : Domain Ω Γ) (hν : 0 < ν) (hT : 0 < T) :
    ∃ U : C(Inputs Ω (Energy Ω) T,History (Energy Ω) T),
    ∃ W : C(Inputs Ω (Energy Ω) T,Velocities Ω T),
    ∀ p : Inputs Ω (Energy Ω) T,
      ∃ a : EnergyVelocity Ω ν T p.1.val p.2,
        (∀ t : Icc (0:ℝ) T, (U p t).val = a.U t) ∧ ⇑(W p) =ᵐ[τ] a.w := by
  let P := Inputs Ω (Energy Ω) T
  have hex (p : P) := dom.exists_energy_velocity hT hν p.1.val p.1.property _ (Lp.memLp p.2)
  let a (p : P) := Classical.choice (hex p)
  let U (p : P) : History (Energy Ω) T :=
    ⟨fun t => ⟨(a p).U t,(a p).tangent t t.property⟩,
      (continuousOn_iff_continuous_domRestrict.mp (a p).continuous).subtype_mk _⟩
  let W (p : P) := (a p).energy.toLp (a p).w
  have he (p : P) : ⇑(W p) =ᵐ[τ] (a p).w := (a p).energy.coeFn_toLp
  have hc (q : P) : ContinuousAt U q ∧ ContinuousAt W q := by
    obtain ⟨C,hC,hb⟩ := forced_bound dom hν hT.le (a q) (Lp.memLp q.2)
    let d := fun p : P => C * (‖p.1-q.1‖^2 + ‖p.2-q.2‖^2)
    have hD : Continuous d := continuous_const.mul
      (((continuous_fst.sub continuous_const).norm.pow 2).add
        ((continuous_snd.sub continuous_const).norm.pow 2))
    have hd : Tendsto d (𝓝 q) (𝓝 0) := by simpa [d] using hD.tendsto q
    have hp (p : P) : C * Reset.penalty p.1.val q.1.val p.2 q.2 T = d p := by
      rw [Reset.penalty,Reset.force_difference]
      rfl
    constructor
    · apply ContinuousMap.tendsto_iff_tendstoUniformly.mpr
      apply Metric.tendstoUniformly_iff.mpr
      intro ε hε
      filter_upwards [hd.eventually (gt_mem_nhds (sq_pos_of_pos hε))] with p h
      intro t
      rw [dist_comm]
      have h' := (hb (Lp.memLp p.2) (a p)).1 _ t.property
      rw [hp p] at h'
      change dist ((a p).U t) ((a q).U t) < ε
      rw [dist_eq_norm]
      exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp (h'.trans_lt h)
    · apply Metric.tendsto_nhds.mpr
      intro ε hε
      filter_upwards [hd.eventually (gt_mem_nhds (sq_pos_of_pos hε))] with p h
      have h' := (hb (Lp.memLp p.2) (a p)).2
      rw [hp p] at h'
      apply (sq_lt_sq₀ dist_nonneg hε.le).mp
      rw [TorusEvolution.dist_sq]
      refine lt_of_eq_of_lt ?_ (h'.trans_lt h)
      apply integral_congr_ae
      filter_upwards [he p,he q] with t ht hu
      rw [ht,hu]
  exact ⟨⟨U,continuous_iff_continuousAt.mpr fun p => (hc p).1⟩,
    ⟨W,continuous_iff_continuousAt.mpr fun p => (hc p).2⟩,
    fun p => ⟨a p,fun _ => rfl,he p⟩⟩

end SingleControl.FreeEvolution
