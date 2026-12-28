module
public import SingleControl.FreeEvolutionJoint
import Mathlib.Tactic.Linarith

/-! # Delayed regularity for the entire unit-viscosity family -/

@[expose] public noncomputable section
namespace SingleControl.FreeEvolution
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace
open Planar.FreeControl
open SingleControl.Reset (Drive)
variable {Ω Γ : Set Plane} {ν T R d s t b l L K : ℝ}
  {x y : H Ω} {F G : ℝ → H Ω}

theorem gap_read (dom : Domain Ω Γ) (hb : b ∈ Ioc (0:ℝ) R)
    (p : Inputs Ω (Energy Ω) R) {z : Scalar Ω} (h : Reset.Gap 1 b p.2 p.1 z)
    (a : EnergyVelocity Ω 1 R p.1.val p.2) :
    val Ω (reconstruction dom.curl_bijective z) = a.U b := by
  obtain ⟨u,w,hw,rfl⟩ := h
  obtain ⟨q,hq,_⟩ := a.restrict_time hb.2
  have hf := (Lp.memLp p.2).mono_measure (Measure.restrict_mono_set _
    (Icc_subset_Icc_right hb.2))
  have hu := (u.unique q dom one_pos hf).1 (right_mem_Icc.mpr hb.1.le)
  rw [reconstruction_curl,hw,hu,hq]

theorem restart_read (dom : Domain Ω Γ) (hb : b ∈ Ioc (0:ℝ) R)
    (ht : t ∈ Icc b R) (p : Inputs Ω (Energy Ω) R)
    (a : EnergyVelocity Ω 1 R p.1.val p.2) (w : X Ω) (hw : val Ω w = a.U b)
    (q : EnergyVelocity Ω 1 (t-b) (val Ω w) (fun r => p.2 (b+r))) :
    q.U (t-b) = a.U t := by
  obtain ⟨u,hu,_⟩ := a.restart dom (Lp.memLp p.2) (Ioc_subset_Icc_self hb)
  obtain ⟨v,hv,_⟩ := u.restrict_time (sub_le_sub_right ht.2 b)
  have hf := Planar.FreeControl.shift (Lp.memLp p.2) hb.1.le ht.2
  have he : ∀ x : H Ω, x = a.U b → ∀ r : EnergyVelocity Ω 1 (t-b) x (fun r => p.2 (b+r)),
      r.U (t-b) = a.U t := by
    rintro _ rfl r
    have hh := (r.unique v dom one_pos hf).1 (right_mem_Icc.mpr (sub_nonneg.mpr ht.1))
    simp only [hh,hv,hu,add_sub_cancel]
  exact he _ hw q

/-- Propagate to one fixed positive time to obtain a continuous strong
initial value, then propagate in the strong space from that time on. -/
theorem unit_delay (dom : Domain Ω Γ) (hb : b ∈ Ioc (0:ℝ) R) :
    ∃ U : C(ℝ × Inputs Ω (Energy Ω) R,X Ω),
      ∀ p : Inputs Ω (Energy Ω) R, ∀ a : EnergyVelocity Ω 1 R p.1.val p.2,
        ∀ t ∈ Icc b R, val Ω (U (t,p)) = a.U t := by
  let P := Inputs Ω (Energy Ω) R
  have hR := hb.1.trans_le hb.2
  obtain ⟨Z,hZ⟩ := Reset.initial_continuous dom one_pos hb.1 hb.2
  let w : P → X Ω := fun p => reconstruction dom.curl_bijective (Z p)
  have hw : Continuous w := (reconstruction dom.curl_bijective).continuous.comp Z.continuous
  have h : UnitMap (val Ω) (1*R) := by rw [one_mul]; exact unit_strong dom hR
  obtain ⟨U,hU⟩ := h.family (P := P) hR one_pos le_rfl (continuous_const (y := 1))
    (fun _ => ⟨le_rfl,le_rfl⟩) (continuous_const (y := b)) (fun _ => hb.1.le)
    hw continuous_snd
  refine ⟨⟨fun z => U (z.1-b,z.2),U.continuous.comp
    ((continuous_fst.sub continuous_const).prodMk continuous_snd)⟩,?_⟩
  intro p a t ht
  have hd : b+(t-b) ≤ R := by linarith [ht.2]
  obtain ⟨q,hq⟩ := hU p (t-b) (sub_nonneg.mpr ht.1) hd p.2 EventuallyEq.rfl
  exact (hq (t-b) (right_mem_Icc.mpr (sub_nonneg.mpr ht.1))).trans
    (restart_read dom hb ht p a (w p) (gap_read dom hb p (hZ p) a) q)

end SingleControl.FreeEvolution
