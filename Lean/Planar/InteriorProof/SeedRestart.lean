module

public import Planar.InteriorProof.SeedFamily
public import Boundary.FreePrefix

/-! # Restarting at a positive time and restoring the original pulse clock -/
@[expose] public noncomputable section
namespace Planar.Interior.Seed
open Set Filter Metric MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff

variable {Ω Γ : Set Plane} {ν T : ℝ} {F : ℝ → H Ω} {x : H Ω}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)
set_option maxHeartbeats 1600000

variable {c : Chart Ω Γ} {d : ℝ} {y w : X Ω}

/-- Modifying a load only after the time of a given endpoint has no effect
on the endpoint assertion. -/
theorem past {G : ℝ → H Ω} (he : EqOn F G (Ioo 0 T))
    (hp : Endpoint c ν T x F (fun _ => 0) (fun _ => 0) (val Ω y)) :
    Endpoint c ν T x G (fun _ => 0) (fun _ => 0) (val Ω y) := by
  obtain ⟨s,h0,hy⟩ := hp
  refine ⟨{s with momentum := ?_},h0,hy⟩
  intro φ hφ hk hs hd χ hχ hk' hs'
  obtain ⟨h₁,h₂,h₃⟩ := s.momentum φ hφ hk hs hd χ hχ hk' hs'
  have he' : (fun t => residual ν (s.U t) (s.u t) (F t) φ χ t) =ᵐ[volume.restrict (Ioo 0 T)]
      (fun t => residual ν (s.U t) (s.u t) (G t) φ χ t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht using by rw [he ht]
  have hi := he'.mono (fun _ ht => congrArg (fun f => ∫ u in Ω, f u) ht)
  exact ⟨he'.mp (h₁.mono (fun _ ht h => h ▸ ht)),h₂.congr hi,(integral_congr_ae (EventuallyEq.symm hi)).trans h₃⟩

/-- The two zero traces agree at concatenation, and the curl agrees by
injectivity of the H¹ jet. -/
theorem concatenate (dom : Domain Ω Γ) (hν : 0 < ν) (hd : 0 < d) (hdT : d < T)
    (hf : MemLp F 2 τ)
    (hp : Endpoint c ν (T-d) x F (fun _ => 0) (fun _ => 0) (val Ω y))
    (a : EnergyVelocity Ω ν d (val Ω y) (fun t => F (T-d+t))) :
    Endpoint c ν T x F (fun _ => 0) (fun _ => 0) (a.U d) := by
  obtain ⟨s,h0,hy⟩ := hp
  obtain ⟨p⟩ := dom.strong_evolution hν d hd y _ (Free.shift_force hf hd.le hdT.le) a
  obtain ⟨r,hr⟩ := a.segment dom hf hd.le hdT.le (p.regular dom c hd.le)
  have hb := sub_pos.mpr hdT
  have hbT := sub_lt_self T hd
  have hv := (s.value (T-d) ⟨hb,le_rfl⟩).trans hy
  have hn : (s.u (T-d)).val 0 ∈ Solenoidal Ω := hv.symm ▸ val_mem Ω y
  let z : X Ω := ⟨(s.u (T-d)).val,(s.u (T-d)).property,hn⟩
  have hw : z = y := val_injective dom.isOpen hv
  have hcurl : curl Ω z = s.ω (T-d) := (isCurl_iff _ _).mp (s.curl (T-d) ⟨hb,le_rfl⟩)
  rw [hw] at hcurl
  have hU := hy.trans r.initial.symm
  have hω := hcurl.symm.trans r.initial_curl.symm
  have hL := hf.mono_measure (Measure.restrict_mono_set _ (Icc_subset_Icc le_rfl hbT.le))
  have hR := hf.mono_measure (Measure.restrict_mono_set _ (Icc_subset_Icc hb.le le_rfl))
  have hzero : tsupport (fun _ : ℝ => (0 : ℝ)) ⊆ Iic (T-d) := by simp
  exact ⟨Free.concatenate s r (Free.terminalFormula hb hL) hb.le hbT hR hzero hzero hU hω,
    (Free.splice_left hb.le s.U r.U).trans h0,(Free.splice_right hbT s.U r.U).trans hr⟩

/-- An arbitrary prefix with zero control, then a strong-start pulse
family in elapsed time, gives actual solutions on the original interval. -/
theorem to_families {K : Type} [MetricSpace K]
    (dom : Domain Ω Γ) (hν : 0 < ν) (hd : 0 < d) (hdT : d < T)
    (hf : MemLp F 2 τ)
    (hp : Endpoint c ν (T-d) x F (fun _ => 0) (fun _ => 0) (val Ω y)) :
    family K ν d y (fun t => F (T-d+t)) w ⊆ families K c ν T x F (val Ω w) := by
  rintro U ⟨α,ha,hu⟩
  let β (k : K) (t : ℝ) := α k (t-(T-d))
  have hb : Coeff T β := by
    have hs := ha.shift (sub_pos.mpr hdT).le
    rwa [sub_add_cancel] at hs
  obtain ⟨J,hJ,hsub,hj⟩ := hb.common
  refine ⟨β,J,hJ,hsub,hb.derivatives,?_⟩
  intro k
  refine ⟨hb.pulses k,hj k,?_⟩
  have he : EqOn F (load F (val Ω w) (β k)) (Ioo 0 (T-d)) := by
    intro t ht
    have hz : β k t = 0 := image_eq_zero_of_notMem_tsupport (fun h =>
      (not_lt.mpr (sub_nonpos.mpr ht.2.le)) ((ha.pulses k).support (tsupport_comp_subset_preimage (α k) (continuous_id.sub continuous_const) h)).1)
    simp [load,hz]
  have hu' := hu k
  have hload : load (fun t => F (T-d+t)) (val Ω w) (α k) =
      (fun t => load F (val Ω w) (β k) (T-d+t)) := by
    funext t
    simp [load,β]
  rw [hload] at hu'
  obtain ⟨a,ha'⟩ := hu'
  rw [ha']
  exact concatenate dom hν hd hdT (load_mem (hb.pulses k) hf _) (past he hp) a

/-- A nonempty compact-family model of actual endpoints for weak initial
velocity. The profile acts on its strong closure by translations. -/
theorem restart (dom : Domain Ω Γ) (hν : 0 < ν) (hT : 0 < T)
    (c : Chart Ω Γ) (hx : x ∈ Solenoidal Ω) (hf : MemLp F 2 τ)
    (hw : curl Ω w ∈ TestSpace Ω) :
    ∃ y : X Ω, ∀ (K : Type) [MetricSpace K] [CompactSpace K],
      let D := family K ν (T/2) y (fun t => F (T-T/2+t)) w
      D.Nonempty ∧ D ⊆ families K c ν T x F (val Ω w) ∧ w ∈ directions D := by
  obtain ⟨z,hz⟩ := dom.free_prefix c hν hT x hx F hf
  have hd := half_pos hT
  have hdT := half_lt_self hT
  have hg := Free.shift_force hf hd.le hdT.le
  have hp := hz.2 (T-T/2) ⟨sub_pos.mpr hdT,sub_le_self _ hd.le⟩
  exact ⟨_,fun K _ _ => ⟨nonempty dom hν hd hg _ _,to_families dom hν hd hdT hf hp,
    available dom hν hd hg hw _⟩⟩

end Planar.Interior.Seed
