module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.Approximation.Torus
public import Planar.Approximation.LateMatching
public import Planar.Approximation.LateDiagonal

/-! # Late endpoint selectors with a time-dependent torus mean -/

@[expose] public noncomputable section
namespace Planar.Approximation.Periodic
open Set Filter MeasureTheory FlowAnalysis ControlFoundations ControlFoundations.Registry
open ControlFoundations.SobolevObservations (H forget variations)
open ControlFoundations.ForcedEvolution (phase)
open ControlFoundations.ForcedTerminal (observePhase forget_phase difference_mem)
open Planar.FiniteControls (Reach reached_mean energy_data)
open Planar.PeriodicData (Energy)
open Planar.Periodic (V lowerSpace forget_lowerSpace)
open scoped Topology ContDiff
attribute [local irreducible] TorusSobolev.HasOrder
set_option maxHeartbeats 1800000

variable {ι : Type} [Fintype ι] {G : ι → C(Torus,Plane)}
  {r m : ℕ} {x : L2} {f : ℝ → L2} {ν T : ℝ}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)

/-- Use joint strong continuity on the full compact comparison cylinder.
The time-dependent spatial mean is included before applying the flow. -/
theorem late_switch (hle : r ≤ m) (hT : 0 < T) (hf : MemL2Hs (m-1) T f)
    {S : ℝ → ℝ → phase m → phase m}
    (hi : ∀ s ∈ Icc 0 T, ∀ y, S s s y = y)
    (hc : ContinuousOn (fun p : ℝ × ℝ × phase m => S p.2.1 p.1 p.2.2)
      {p | 0 ≤ p.1 ∧ p.1 ≤ p.2.1 ∧ p.2.1 ≤ T})
    (x : L2) {D : Set (Vorticity m)} (hD : IsCompact D) {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ b ∈ Ioo 0 T, T-b < δ →
      ∀ w ∈ D, dist (observePhase hle (S T b (family m x f b w)))
      (translate (base hle x f T) (variation hle w)) < η := by
  let J := Icc (0:ℝ) T ×ˢ D
  let P (z : ℝ × Vorticity m) := family m x f z.1 z.2
  have hP : ContinuousOn P J :=
    ((constant m).continuous.comp_continuousOn
      ((continuous_mean (x := x) hT.le hf).comp continuous_fst.continuousOn
        (fun _ h => h.1))).add ((direction m).continuous.comp continuous_snd).continuousOn
  obtain ⟨δ,hδ,h⟩ := late_diagonal hT hD hi hc (family m x f) hP (observePhase hle).continuous hη
  refine ⟨δ,hδ,?_⟩
  intro b hb hb' w hw
  have he : observePhase hle (family m x f T w) =
      translate (base hle x f T) (variation hle w) := by
    rw [family,map_add]
    rfl
  rw [← he]
  exact h b hb hb' w hw

/-- Endpoints on the actual fixed-mean fibre, before applying the
observation map. -/
theorem match_variations_late (hle : r ≤ m) (hm : 1 ≤ m) (hν : 0 < ν) (hT : 0 < T)
    (hx : Velocity x) (hf : MemL2Hs (m-1) T f) (hr : ∀ᵐ t ∂τ, IsReal (f t))
    (hG : ∀ i, mean (toL2 (G i)) = 0)
    {k : ℕ} (L : variations r →L[ℝ] (Fin k → ℝ))
    (hu : LateSelectors L.range T (comparison m x f) (before G ν T x f))
    (v : variations r) {ε : ℝ} (hε : 0 < ε) :
    ∃ w ∈ attainable G ν T x f (base hle x f T), ‖w-v‖ < ε ∧ L w = L v := by
  let B := base hle x f T
  have he := energy_data hf
  refine match_of_late (variation hle) (dense_variation hle) _ (translate_isometry B)
    (comparison m x f) (before G ν T x f) _ ?_ L hu v ε hε
  intro D hD η hη
  obtain ⟨S,hi,hsol,hc,_⟩ := Extras.TorusJoint.lemma_A_1_iii hm hν hT hf hr
  obtain ⟨δ,hδ,hnear⟩ := late_switch hle hT hf hi hc x hD hη
  refine ⟨δ,hδ,?_⟩
  intro b hb hb'
  obtain ⟨A,_,hA⟩ := PeriodicData.lemma_3_2_i hm le_rfl hν hb.1.le hb.2 le_rfl hf hr
  let Z : C(Energy,H r) := ⟨fun z => lowerSpace hle (A z).val,
    (lowerSpace hle).continuous.comp (continuous_subtype_val.comp A.continuous)⟩
  have hd := sub_pos.mpr hb.2
  have hZ (z : Energy) (u : ℝ → L2) (h : Solution ν (T-b) z.val (fun t => f (b+t)) u) :
      forget r (Z z) = u (T-b) := (forget_lowerSpace hle _).trans ((hA z).2 u h)
  refine ⟨Z,?_,?_⟩
  · intro w hw
    obtain ⟨u,hs,he'⟩ := hsol b T hb.1.le hb.2 le_rfl (family m x f b w)
    have hj := he' (T-b) (right_mem_Icc.mpr hd.le)
    rw [add_sub_cancel] at hj
    have hz : Z (comparison m x f b w) = observePhase hle (S T b (family m x f b w)) := by
      apply Subtype.ext
      exact (hZ (comparison m x f b w) u hs).trans (hj.trans (forget_phase _ _).symm)
    rw [hz]
    exact hnear b hb hb' w hw
  · intro z hz
    obtain ⟨u,hs⟩ := (hA z).1
    have hreach : Reach G ν f 0 T x (forget r (Z z)) := by
      rw [hZ z u hs]
      exact continue_run hb hz hs
    obtain ⟨hv,hmean⟩ := reached_mean hT hx he hr hG hreach
    have hmem : Z z - B ∈ variations r := difference_mem hv (base_velocity hle)
      (by rw [base_value]; exact (constant_mean _ hv hmean).symm)
    let w : variations r := ⟨Z z - B,hmem⟩
    have hw : translate B w = Z z := add_sub_cancel _ _
    exact ⟨w,show Reach G ν f 0 T x (forget r (translate B w)) from hw.symm ▸ hreach,hw⟩

/-- Only the restriction of some extension to the zero-mean directions
is used to specify the test balls. -/
def LateFor (G : ι → C(Torus,Plane)) (ν T : ℝ) (x : L2) (f : ℝ → L2)
    {k : ℕ} (L : V r →L[ℝ] (Fin k → ℝ)) : Prop :=
  ∃ A : H r →L[ℝ] (Fin k → ℝ), (∀ v : V r, A v.val = L v) ∧
    LateSelectors (A.domRestrict (variations r)).range T
      (comparison (max 1 r) x f) (before G ν T x f)

/-- The paper's assumption (3.5) supplies these selectors. -/
theorem Hypothesis.late (hu : Hypothesis G (max 1 r) ν T x f)
    (hν : 0 < ν) (hT : 0 < T) (hx : Velocity x)
    (hf : MemL2Hs (max 1 r - 1) T f) (hr : ∀ᵐ t ∂τ, IsReal (f t))
    {k : ℕ} (L : V r →L[ℝ] (Fin k → ℝ)) :
    LateFor G ν T x f L := by
  obtain ⟨A,hA⟩ := Planar.Periodic.extend_observation L
  have hU := uniform_of_approximation hν hx (energy_data hf) hr hu
  exact ⟨A,hA,hU.late_range hT (A.domRestrict (variations r))⟩

/-- The full conclusion (2.7) with the actual mean, physical volume norm,
and exact finite observations. No independence assumption on the rows. -/
theorem proposition_3_3_late (hν : 0 < ν) (hT : 0 < T) (hx : Velocity x)
    (hf : MemL2Hs (max 1 r - 1) T f) (hr : ∀ᵐ t ∂τ, IsReal (f t))
    (hG : ∀ i, mean (toL2 (G i)) = 0)
    (v : V r) (hv : mean (forget r v.val) = mean x + ∫ t in (0:ℝ)..T, mean (f t))
    {k : ℕ} (L : V r →L[ℝ] (Fin k → ℝ))
    (hu : LateFor G ν T x f L) {ε : ℝ} (hε : 0 < ε) :
    FiniteControls.Hits G ν T ε f x v L := by
  have hle := le_max_right 1 r
  let B := base hle x f T
  let target : variations r := ⟨v.val-B,difference_mem v.property (base_velocity hle)
    (by rw [base_value]; exact (constant_mean _ v.property hv).symm)⟩
  obtain ⟨A,hA,hs⟩ := hu
  obtain ⟨q,hq,hd,hp⟩ := match_variations_late hle (le_max_left 1 r) hν hT hx hf hr hG
    (A.domRestrict (variations r)) hs target (div_pos hε period_pos)
  have hreach : Reach G ν f 0 T x (forget r (B+q.val)) := hq
  obtain ⟨α,hα,U,hU,hfinal⟩ := hreach.at_zero
  have hy : Velocity (forget r (B+q.val)) := by
    rw [← hfinal]
    exact hU.solenoidal T (right_mem_Icc.mpr hT.le)
  let y : V r := ⟨B+q.val,hy⟩
  have hdif : y.val-v.val = q.val-target.val := by
    change B+q.val-v.val = q.val-(v.val-B)
    abel
  refine ⟨α,hα,U,hU,y,hfinal.symm,?_,?_⟩
  · have hend : U T = forget r y.val := hfinal
    rw [hend,← map_sub,SobolevObservations.hsNorm_eq,hdif,mul_comm]
    exact (lt_div_iff₀ period_pos).mp hd
  · rw [← hA y,← hA v,← sub_eq_zero,← map_sub,hdif,map_sub,sub_eq_zero]
    exact hp

end Planar.Approximation.Periodic
