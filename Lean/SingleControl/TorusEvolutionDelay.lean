module
public import SingleControl.TorusEvolutionData
import ControlFoundations.ForceShift
import Mathlib.Tactic.Linarith

/-! # Delayed evaluation in higher Sobolev topologies -/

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

variable {d l L : ℝ}

theorem shifted_congr {x : L2} {f g u : ℝ → L2} (hs : 0 ≤ s) (ht : s+d ≤ T)
    (hf : f =ᵐ[volume.restrict (Icc 0 T)] g)
    (hu : Solution ν d x (fun r => f (s+r)) u) :
    Solution ν d x (fun r => g (s+r)) u := by
  have hμ := Measure.restrict_mono_set (volume : Measure ℝ)
    (show Icc s (s+d) ⊆ Icc 0 T from Icc_subset_Icc hs ht)
  have he := (ForceCost.translate s d).quasiMeasurePreserving.ae
    (hf.filter_mono (ae_mono hμ))
  exact ForceProjection.solution_congr
    (he.mono fun _ h => congrArg ForceProjection.project h) hu

/-- Simultaneous continuity of the delayed solution map from V⁰ to Vʲ,
also varying viscosity and the total force. The solution is given for
every representative of the force, in elapsed time starting at s. -/
theorem smoothing (hm : 1 ≤ m) (hj : j ≤ m) (hl : 0 < l) (hL : l ≤ L)
    (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ T) :
    ∃ S : Parameters 0 m l L T → Strong j, Continuous S ∧
      ∀ (p : Parameters 0 m l L T) (f : ℝ → L2),
        force p.2.2 =ᵐ[volume.restrict (Icc 0 T)] f →
        ∃ u, Solution p.2.1.val (t-s) (forget 0 p.1.val) (fun r => f (s+r)) u ∧
          forget j (S p).val = u (t-s) := by
  let P := Parameters 0 m l L T
  have hT := (hs.trans_lt hst).trans_le ht
  have hd : t-s ∈ Icc 0 T := ⟨sub_nonneg.mpr hst.le,(sub_le_self _ hs).trans ht⟩
  have he : s+(t-s) ≤ T := by linarith
  obtain ⟨U,W,Z,hW,_,h⟩ := family (P := P) hm hj hT hd (.inl (sub_pos.mpr hst)) hl hL
    (continuous_subtype_val.comp continuous_snd.fst) (fun p => p.2.1.property)
    (continuous_const (y := s)) (fun _ => hs) continuous_fst continuous_snd.snd
  let a : Icc (t-s) T := ⟨t-s,le_rfl,hd.2⟩
  have hv (p : P) : Velocity ((W p a).val) := by
    change Velocity (forget j (W p a))
    rw [(h p).1.value]
    exact ((h p).2 _ hd.1 he).solenoidal _ ⟨hd.1,le_rfl⟩
  exact ⟨fun p => ⟨W p a,hv p⟩,(hW.eval continuous_const).subtype_mk hv,
    fun p _ hf => ⟨U p,shifted_congr hs he hf ((h p).2 _ hd.1 he),(h p).1.value a⟩⟩

theorem Evolves.representatives {S : ℝ → ℝ → Parameters j m l L T → Strong j}
    (h : Evolves m (fun p => p.2.1.val) Prod.fst (fun p => p.2.2) S)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) (p : Parameters j m l L T) {f : ℝ → L2}
    (hf : force p.2.2 =ᵐ[volume.restrict (Icc 0 T)] f) :
    ∃ u, Solution p.2.1.val (t-s) (forget j p.1.val) (fun r => f (s+r)) u ∧
      ∀ r ∈ Icc 0 (t-s), u r = forget j (S (s+r) s p).val := by
  obtain ⟨u,hu,he⟩ := h.2.1 s t hs hst ht p
  exact ⟨u,shifted_congr hs (by linarith) hf hu,he⟩

end SingleControl.TorusEvolution
