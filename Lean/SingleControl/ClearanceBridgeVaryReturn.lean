module
public import SingleControl.ClearanceBridge

/-! # Common return durations for a whole interval of pulse sizes -/

@[expose] public noncomputable section
namespace SingleControl.ClearanceBridge.Vary
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff Topology InnerProductSpace

open SingleControl.Reversal SingleControl.Cone.Transition

open Metric SingleControl.Bracket
variable {K K' Ω Γ A : Set Plane} {u v : Plane → ℝ} (Y : Extension.Flow K u)
    (Z : Extension.Flow K' v) {σ R : ℝ}
local notation "μ" => volume.restrict Ω


theorem uniform_return (dom : Domain Ω Γ)
    (hR : Ω ⊆ closedBall (0:Plane) R) :
    ∃ L ≥ 0, ∀ q > 0, ∀ C : ℝ, ∀ᶠ δ : ℝ in 𝓝[>] 0,
      ∀ σ ∈ Icc (0:ℝ) 1, ∀ D : Drift Ω, Cut.Tracks D (-Y.Z) σ δ C →
        ∀ x : Plane, (∀ t ∈ Icc (0:ℝ) 1, negPath Y σ x t ∈ closedBall (0:Plane) R) →
        follows D (Cut.speed (-Y.Z) σ) (negPath Y σ x) L q := by
  obtain ⟨L,hL⟩ := (Cut.speed_smooth Y.smooth.neg 1).contDiffOn.exists_lipschitzOnWith
    (by simp) ((convex_Icc (0:ℝ) 1).prod (convex_closedBall _ _))
    (isCompact_Icc.prod (isCompact_closedBall (0:Plane) R))
  refine ⟨L,L.coe_nonneg,?_⟩
  intro q hq C
  have h : Tendsto (fun δ : ℝ => Real.sqrt δ * C) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((Real.continuous_sqrt.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))).mul_const C
  filter_upwards [h.eventually (gt_mem_nhds (mul_pos (arcWeight_pos L) hq))] with δ hδ
  rintro σ hσ D ⟨e,hd,he⟩ x hx
  refine ⟨e,⟨hd.1,?_⟩,he.trans hδ.le⟩
  filter_upwards [hd.2,ae_restrict_mem measurableSet_Icc] with t ht ht'
  obtain ⟨hp,U,hu,hv⟩ := ht
  refine ⟨hp,U,hu,?_⟩
  filter_upwards [hv,ae_restrict_mem dom.isOpen.measurableSet] with y hy hyΩ
  have h' := hL.dist_le_mul (t,y) ⟨ht',hR hyΩ⟩ (t,negPath Y σ x t) ⟨ht',hx t ht'⟩
  rw [Prod.dist_eq,dist_self,max_eq_right dist_nonneg,dist_eq_norm] at h'
  have h'₀ : ∀ x, Cut.speed (-Y.Z) σ t x = σ • Cut.speed (-Y.Z) 1 t x := by
    intro x
    rw [Cut.speed,Cut.speed,one_mul,smul_smul]
  have hu : ‖Cut.speed (-Y.Z) σ t y - Cut.speed (-Y.Z) σ t (negPath Y σ x t)‖ ≤
      ↑L * dist y (negPath Y σ x t) := by
    rw [h'₀,h'₀,← smul_sub,norm_smul,Real.norm_of_nonneg hσ.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hσ.2).trans h'
  rw [one_mul] at hy
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add hy
    (hu.trans (mul_le_mul_of_nonneg_left (spatial_distance _ _) L.coe_nonneg))).trans_eq
    (add_comm _ _))
variable [pa : GatePair] {c : Chart Ω Γ} {w : HarmonicLifts c} {l : TraceLifts w}
    {ν : ℝ} {Y : Extension.Flow (closure Ω) u}

def Pull (l : TraceLifts w) (Y : Extension.Flow (closure Ω) u) (ν R : ℝ) :=
  ∀ q > 0, ∀ M ≥ 0, ∀ B : ℝ, ∀ ι > 0,
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ σ ∈ Icc (0:ℝ) 1, ∀ b ≥ δ, ∀ F : ℝ → H Ω,
      MemLp F 2 (volume.restrict (Icc 0 b)) → ∀ x : X Ω,
      (∃ s : Cut.Segment l ν σ b δ F x, s.graphBound) ∧
      (‖curl Ω x‖^2 + Cut.tail ν b δ F ≤ B → Real.sqrt (Cut.tail ν b δ F) ≤ ι →
        ∀ s : Cut.Segment l ν σ b δ F x, s.graphBound →
        ∀ A : Set Plane, (∀ y ∈ Ω, y ∈ A → ∀ t ∈ Icc (0:ℝ) 1,
          negPath Y σ y t ∈ closedBall (0:Plane) R) → ∀ β : ℝ,
          Moves Ω A (negPath Y σ) (curl Ω x) (s.z b) β M M q ι)

theorem pull (hy : Aligns l Y) (hν : 0 < ν) (hR : Ω ⊆ closedBall (0:Plane) R) :
    Pull l Y ν R := by
  intro q hq M hM B ι hι
  obtain ⟨L,hL,ht⟩ := uniform_return Y w.mean.dom hR
  obtain ⟨C,hc⟩ := return_bulk l hν B
  obtain ⟨d,hd⟩ := decay_small M (half_pos hι)
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one,room_small ν d L hq,ht q hq C]
    with δ hδ hr he
  intro σ hσ b hb F hf x
  refine ⟨Cut.segment_exists l hν σ hδ.1 hb x hf,?_⟩
  intro hB hcost s hs A hclear β
  have hb' : 0 ≤ b-δ*1 := by simpa using sub_nonneg.mpr hb
  obtain ⟨D,z,G,hz,hi,h₁,hD⟩ := hc s hs hδ.1 hδ.2.le hb' hf hB
  have h₀ : ∀ᵐ y ∂μ, |(0 : Scalar Ω) y| ≤ 0 := by
    filter_upwards [Lp.coeFn_zero ℝ 2 μ] with y hy
    rw [hy]
    simp
  have hm := moves_of_path (B := β) w.mean.dom hν hδ.1 hb' hf hz hM hL hq hr hd hcost
    (A := A) (a := negPath Y σ) (V := Cut.speed (-Y.Z) σ)
    (fun y hyΩ hyA => ⟨negPath_end Y σ y,negPath_curve Y σ y,
      he σ hσ D (hy.replace hD) y (hclear y hyΩ hyA)⟩) h₀
    (h₀.mono fun _ h _ => h.trans (half_pos hι).le)
  rwa [hi,← h₁,add_zero,add_zero] at hm

end SingleControl.ClearanceBridge.Vary
