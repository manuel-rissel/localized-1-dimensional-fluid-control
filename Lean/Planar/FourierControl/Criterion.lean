module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.FourierControl.Heat

/-! # Corollary 6.4, equivalence of the arithmetic and control statements -/

@[expose] public noncomputable section
namespace Planar.FourierControl
open Set Filter MeasureTheory FlowAnalysis ControlFoundations Planar.Fourier
open RealSmoothSobolev (SmoothField realize smooth periodic)
open Planar.FourierInteraction
open ControlFoundations.Registry (period period_pos)
open FourierLeray (Frequency Coefficient)
open TorusFourier (fourier TorusL2)
open PhysicalPhaseSpace (solenoidalFields)
open scoped Topology ContDiff ComplexConjugate
attribute [local irreducible] TorusSobolev.HasOrder
set_option maxHeartbeats 1500000

variable {Z : Set Freq}

theorem common_circle (h : ¬∃ k ∈ Z, ∃ l ∈ Z, lenSq k ≠ lenSq l) :
    ∃ r : ℤ, ∀ k ∈ Z, lenSq k = r := by
  by_cases hz : Z.Nonempty
  · obtain ⟨l,hl⟩ := hz
    exact ⟨lenSq l, fun k hk => by_contra fun hn => h ⟨k,hk,l,hl,hn⟩⟩
  exact ⟨0,fun k hk => (hz ⟨k,hk⟩).elim⟩

theorem off_circle (r : ℤ) : ∃ k : Freq, k ≠ 0 ∧ lenSq k ≠ r := by
  by_cases h : r = 1
  · exact ⟨(1,1),by simp,by norm_num [lenSq,h]⟩
  exact ⟨(1,0),by simp,by simpa [lenSq] using Ne.symm h⟩

theorem off_circle_excluded {r : ℤ} (h : ∀ k ∈ Z, lenSq k = r)
    {k : Freq} (hk : k ≠ 0) (hd : lenSq k ≠ r) :
    ∃ b : Bool, mode k b ∉ Modes.hull phases Z := by
  have hn : ∃ b : Bool, realize 0 (mode k b) ≠ 0 := by
    rcases excited 0 hk with e|e
    · refine ⟨false,?_⟩
      intro he
      change realize 0 (phases.cosine k) = 0 at he
      rw [he,show (0 : TorusSobolev.Sobolev ((0 : ℕ) : ℝ)).val = 0 from rfl,map_zero] at e
      exact e rfl
    · refine ⟨true,?_⟩
      intro he
      change realize 0 (phases.sine k) = 0 at he
      rw [he,show (0 : TorusSobolev.Sobolev ((0 : ℕ) : ℝ)).val = 0 from rfl,map_zero] at e
      exact e rfl
  obtain ⟨b,hb⟩ := hn
  refine ⟨b,fun hm => hd ?_⟩
  have he := smul_left_injective ℝ hb ((eigen_mode 0 k b).symm.trans (eigen_hull 0 h hm))
  have he' := mul_left_cancel₀ (pow_ne_zero 2 period_pos.ne') he
  exact_mod_cast he'

theorem different_lengths [Fintype Z] (h : FiniteControls.Controls (profiles Z)) :
    ∃ k ∈ Z, ∃ l ∈ Z, lenSq k ≠ lenSq l := by
  by_contra hn
  obtain ⟨r,hr⟩ := common_circle hn
  obtain ⟨k,hk,hd⟩ := off_circle r
  obtain ⟨b,hb⟩ := off_circle_excluded hr hk hd
  rw [profiles_eq] at h
  have ht := terminal_closure h (sol k b) (mean_zero k b)
  obtain ⟨v,hv,he⟩ := shell_obstruction hr ht
  exact hb (RealSmoothSobolev.realize_injective 0 he ▸ hv)

/-- The two lattice hypotheses are necessary and sufficient for (2.7)
with the given family. No independent assumption on the Fourier support
of solutions or on the regularity of weak solutions is used. -/
theorem lattice_iff_controls [Fintype Z] (hz : ∀ k ∈ Z, k ≠ 0) :
    Lattice Z ↔ FiniteControls.Controls (profiles Z) :=
  ⟨controls_of_lattice hz,fun h => ⟨full_subgroup h,different_lengths h⟩⟩

end Planar.FourierControl
