module
public import SingleControl.TorusEvolutionFamily
import Mathlib.Tactic.Linarith

/-! # Evaluation at elapsed time, including the diagonal -/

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

variable {P : Type} [MetricSpace P] {v : P → ℝ} {l L : ℝ}

def triangle (T : ℝ) (P : Type) : Set (ℝ × ℝ × P) :=
  {p | 0 ≤ p.1 ∧ p.1 ≤ p.2.1 ∧ p.2.1 ≤ T}

def Evolves (m : ℕ) (v : P → ℝ) (x : P → Strong j) (f : P → Load (m-1) T)
    (S : ℝ → ℝ → P → Strong j) : Prop :=
  (∀ s ∈ Icc 0 T, ∀ p, S s s p = x p) ∧
  (∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T → ∀ p, ∃ u,
    Solution (v p) (t-s) (forget j (x p).val) (fun r => force (f p) (s+r)) u ∧
      ∀ r ∈ Icc 0 (t-s), u r = forget j (S (s+r) s p).val) ∧
  ContinuousOn (fun z : ℝ × ℝ × P => S z.2.1 z.1 z.2.2) (triangle T P)

theorem at_elapsed_time {W : Icc (0:ℝ) T × P → Trace j 0 T} (hw : Continuous W)
    {S : ℝ → ℝ → P → Strong j}
    (he : ∀ s t : ℝ, ∀ hs : s ∈ Icc 0 T, ∀ hd : t-s ∈ Icc 0 T,
      t ≤ T → ∀ p : P, (S t s p).val = W (⟨s,hs⟩,p) ⟨t-s,hd⟩) :
    ContinuousOn (fun z : ℝ × ℝ × P => S z.2.1 z.1 z.2.2) (triangle T P) := by
  let D := triangle T P
  have hs (z : D) : z.val.1 ∈ Icc 0 T :=
    ⟨z.property.1,z.property.2.1.trans z.property.2.2⟩
  have hd (z : D) : z.val.2.1-z.val.1 ∈ Icc 0 T :=
    ⟨sub_nonneg.mpr z.property.2.1,(sub_le_self _ z.property.1).trans z.property.2.2⟩
  have cs : Continuous (fun z : D => (⟨z.val.1,hs z⟩ : Icc 0 T)) :=
    continuous_subtype_val.fst.subtype_mk hs
  have cd : Continuous (fun z : D => (⟨z.val.2.1-z.val.1,hd z⟩ : Icc 0 T)) :=
    (continuous_subtype_val.snd.fst.sub continuous_subtype_val.fst).subtype_mk hd
  apply continuousOn_iff_continuous_domRestrict.mpr
  apply Topology.IsInducing.subtypeVal.continuous_iff.mpr
  exact ((hw.comp (cs.prodMk continuous_subtype_val.snd.snd)).eval cd).congr
    fun z => (he _ _ (hs z) (hd z) z.property.2.2 _).symm

theorem evaluate {x : P → Strong j} {f : P → Load (m-1) T}
    {U : Icc (0:ℝ) T × P → ℝ → L2} {W : Icc (0:ℝ) T × P → Trace j 0 T}
    {Z : Icc (0:ℝ) T × P → Gradient j 0 T}
    (hw : Continuous W)
    (h : ∀ p : Icc (0:ℝ) T × P, Reads (U p) (W p) (Z p) ∧
        ∀ d : ℝ, 0 ≤ d → p.1.val + d ≤ T → Solution (v p.2) d (forget j (x p.2).val)
          (fun t => force (f p.2) (p.1.val+t)) (U p)) :
    ∃ S, Evolves m v x f S := by
  have ht (s t : ℝ) (hs : s ∈ Icc 0 T) (hd : t-s ∈ Icc 0 T) (hT : t ≤ T) (p : P) :
      Velocity ((W (⟨s,hs⟩,p) ⟨t-s,hd⟩).val) := by
    change Velocity (forget j (W (⟨s,hs⟩,p) ⟨t-s,hd⟩))
    rw [(h _).1.value]
    exact ((h (⟨s,hs⟩,p)).2 _ hd.1 (by dsimp; linarith)).solenoidal _ ⟨hd.1,le_rfl⟩
  let S := fun t s p => if hg : s ∈ Icc 0 T ∧ t-s ∈ Icc 0 T ∧ t ≤ T then
    (⟨W (⟨s,hg.1⟩,p) ⟨t-s,hg.2.1⟩,ht s t hg.1 hg.2.1 hg.2.2 p⟩ : Strong j) else x p
  have he (s t : ℝ) (hs : s ∈ Icc 0 T) (hd : t-s ∈ Icc 0 T) (hT : t ≤ T) (p : P) :
      (S t s p).val = W (⟨s,hs⟩,p) ⟨t-s,hd⟩ := by
    unfold S
    rw [dite_eq_left (show s ∈ Icc 0 T ∧ t-s ∈ Icc 0 T ∧ t ≤ T from ⟨hs,hd,hT⟩)]
  refine ⟨S,?_,?_,at_elapsed_time hw he⟩
  · intro s hs p
    have hd : s-s ∈ Icc 0 T := by rw [sub_self]; exact ⟨le_rfl,hs.1.trans hs.2⟩
    apply Subtype.ext
    rw [he s s hs hd hs.2]
    apply Subtype.ext
    change forget j _ = forget j _
    rw [(h _).1.value]
    simpa only [sub_self] using ((h (⟨s,hs⟩,p)).2 0 le_rfl
      (by dsimp; simpa only [add_zero] using hs.2)).initial
  · intro s t hs hst ht' p
    have hsT : s ∈ Icc 0 T := ⟨hs,hst.trans ht'⟩
    refine ⟨U (⟨s,hsT⟩,p),(h (⟨s,hsT⟩,p)).2 _ (sub_nonneg.mpr hst) (by dsimp;linarith),?_⟩
    intro r hr
    have hd : s+r-s ∈ Icc 0 T := by rw [add_sub_cancel_left]; exact ⟨hr.1,by linarith [hr.2]⟩
    rw [he s (s+r) hsT hd (by linarith [hr.2]),(h _).1.value]
    simp

theorem joint (hm : 1 ≤ m) (hj : j ≤ m) (hT : 0 < T) (hl : 0 < l) (hL : l ≤ L)
    (hv : Continuous v) (hp : ∀ p, v p ∈ Icc l L)
    {x : P → Strong j} (hx : Continuous x) {f : P → Load (m-1) T} (hf : Continuous f) :
    ∃ S, Evolves m v x f S := by
  obtain ⟨U,W,Z,hw,_,h⟩ := family (P := Icc (0:ℝ) T × P) hm hj hT (b := 0)
    ⟨le_rfl,hT.le⟩ (.inr rfl) hl hL (hv.comp continuous_snd) (fun z => hp z.2)
    (continuous_subtype_val.comp continuous_fst) (fun z => z.1.property.1)
    (hx.comp continuous_snd) (hf.comp continuous_snd)
  exact evaluate (m := m) (v := v) (x := x) (f := f) hw h

end SingleControl.TorusEvolution
