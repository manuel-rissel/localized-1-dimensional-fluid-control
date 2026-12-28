module
public import SingleControl.ClearanceBridgeVaryCone

/-! # Continuous playback of a varying compact family of positive and return pulses -/

@[expose] public noncomputable section
namespace SingleControl.ClearanceBridge.Vary
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff Topology InnerProductSpace

open SingleControl.Reversal SingleControl.Cone.Transition

open Planar.ArcControl SingleControl.Reset SingleControl.JointWall
open SingleControl.Cone.Rough SingleControl.Wall

variable {Ω Γ : Set Plane} {dom : Domain Ω Γ} {c : Arcs Ω Γ} {p : Densities c}
  {Y : H Ω} {φ α β : ℝ → ℝ} {T a b d e σ w η ε : ℝ} {A : Type} [TopologicalSpace A]
  {K : Type} [TopologicalSpace K] [CompactSpace K] [T2Space K]
  {X Z : C(K,Scalar Ω)} {F : C(K,Drive Ω T)}

variable [CompactSpace A] [T2Space A] {D : Chart Ω (frontier Ω)} {W : A → ℝ}

section Forward

variable {q : ℝ → ℝ} (hψ : SingleControl.Inlet.Trace c (φ+q))
    (hn : ∃ y, (φ+q) y ≠ 0) {m : @HarmonicLifts (Wall.pair p hψ hn) _ _ D}
    (j : @TraceLifts (Wall.pair p hψ hn) _ _ D m)

theorem copy_push (hY : ProfileLift p Y) (hφ : SingleControl.Inlet.Trace c φ)
    (hD : c.Aligned D) (h : Signed.Positive p φ q ∨ JointWall.Available dom c Y φ q)
    (hc : ConeRealization dom p Y φ) (hw : Continuous W) (hσ : 0 < σ)
    (hp : ∀ i, W i ∈ Ioc 0 σ) :
    CopiesAt dom c Y φ (fun i => @pushRun _ _ (Wall.pair p hψ hn) D m j 1 (2/3) (W i)) W (σ+σ) := by
  let pa : GatePair := Wall.pair p hψ hn
  intro T a d ha hd ht K _ _ _ u X F
  obtain ⟨f,hf⟩ := joint_drive ha hd.le ht F
  obtain ⟨V,hV⟩ := uniform_evolution j hd X hf (regular_zero _)
    (uniform_signal (p := fun i : Margin d × K => W (u i.2)) density_push hd continuous_fst a
      (hw.comp (u.continuous.comp continuous_snd))).scale
  refine copies_margins (u := u) (G := fun i => pushRun j 1 (2/3) (W i)) (mass := W) hd V ?_ ?_
  · intro k
    exact push_origin j hd (hV (startMargin hd) k)
  intro r hr ε hε
  have hb := margin_background density_push hd hw hr
  obtain ⟨g,hg⟩ := traces (A := fun i => padded Cone.Transition.ψ (W i) d r) hψ
    (by simpa using hb.joint 0) d
  have hpos (i t) : 0 ≤ padded Cone.Transition.ψ (W i) d r t :=
    mul_nonneg (div_nonneg (hp i).1.le (span_pos hd r).le) (Cone.Transition.nonneg _)
  obtain ⟨B,hB⟩ := push_trace hc hφ h hd hσ hε ((recover dom).comp X) f hb hpos hg
  refine realized hB hY hφ ha hd hf (fun i => density_push.pad_mass _ hd r)
    (fun i t ht => (density_push.pad_bound _ hd r t ht).trans
      ((abs_of_pos (hp i).1).trans_le (hp i).2)) (Z := V.curry r) ?_
  intro k
  obtain ⟨s,hs,he⟩ := hV r k
  rw [hY.unique (profile_lift p hψ hn hD j) dom]
  exact push_reads dom hD hψ rfl hd (density_push.control _ hd hr) (force_interval ha ht (F k)) (hf k) (hg _) s hs he

end Forward

variable {m : @HarmonicLifts p.gates _ _ D} (j : @TraceLifts p.gates _ _ D m)

theorem copy_pull (hY : ProfileLift p Y) (hφ : SingleControl.Inlet.Trace c φ)
    (hD : c.Aligned D) (h : ConeRealization dom p Y φ) (hw : Continuous W) (hσ : 0 < σ)
    (hp : ∀ i, W i ∈ Ioc 0 σ) :
    CopiesAt dom c Y φ (fun i => @pullRun _ _ p.gates D m j 1 (W i)) (-W) (σ+σ) := by
  let pa : GatePair := p.gates
  intro T a d ha hd ht K _ _ _ u' X F
  obtain ⟨f,hf⟩ := joint_drive ha hd.le ht F
  obtain ⟨V,hV⟩ := uniform_evolution j hd X hf
    (uniform_signal (p := fun i : Margin d × K => -W (u' i.2)) density_pull hd continuous_fst a
      (hw.comp (u'.continuous.comp continuous_snd)).neg) (regular_zero _)
  refine copies_margins (u := u') (G := fun i => pullRun j 1 (W i)) (mass := -W) hd V ?_ ?_
  · intro k
    exact pull_origin j hd (hV (startMargin hd) k)
  intro r hr ε hε
  have hb := margin_background density_pull hd hw.neg hr
  have hneg (i t) : padded Profiles.ρ (-W i) d r t ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hp i).1.le) (span_pos hd r).le)
      (Profiles.ρ_nonneg _)
  obtain ⟨B,hB⟩ := pull_trace h hφ hd hσ hε ((recover dom).comp X) f hb hneg
  refine realized hB hY hφ ha hd hf (fun i => density_pull.pad_mass _ hd r)
    (fun i t ht => (density_pull.pad_bound _ hd r t ht).trans
      (((abs_neg (W i)).trans (abs_of_pos (hp i).1)).trans_le (hp i).2)) (Z := V.curry r) ?_
  intro k
  let α := padded Profiles.ρ (-W (u' k)) d r
  obtain ⟨s,hs,he⟩ := hV r k
  obtain ⟨M,⟨l⟩⟩ := dom.velocity_interpolation
  have hc : Continuous (JointWall.delay a α) :=
    (density_pull.smooth_pad _ _).continuous.comp (continuous_id.sub continuous_const)
  obtain ⟨u,hu⟩ := Cut.zero_segment dom hY hD j hc s hs hd
    (force_interval ha ht (F k)) l (hf k)
  have hbg : (fun t => JointWall.delay a α (a+t) • Y) = fun t => α t • Y := by
    funext t
    rw [JointWall.delay,add_sub_cancel_left]
  rw [hbg] at hu
  refine ⟨M,l,u,(fun t => (Reset.recover dom (s.z (a+t))).val),?_,?_⟩
  · rw [ContinuousMap.zero_apply,map_zero]
    exact hu
  · change _ = (Reset.recover dom (V (r,k))).val
    rw [he]

end SingleControl.ClearanceBridge.Vary
