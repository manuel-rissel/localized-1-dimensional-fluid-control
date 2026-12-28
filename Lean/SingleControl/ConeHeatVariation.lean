module
public import SingleControl.ConeHeatRegularData

/-! # Continuity of the effective endpoint under arbitrary trace perturbations -/

@[expose] public noncomputable section
namespace SingleControl.Cone.Passive
open Set LocalizedBoundary LocalizedBoundary.Spatial MeasureTheory Filter Topology
open scoped InnerProductSpace ContDiff
open Planar.ArcControl SingleControl.Pulse SingleControl.Cone.Rough
open SingleControl.Reset (Drive Gap)
set_option maxHeartbeats 750000
variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p : Densities c}
  {φ α : ℝ → ℝ} {h : Domain Ω Γ} {Y : H Ω} {T a d η ε b : ℝ}
  {K L : Type} [TopologicalSpace K] [TopologicalSpace L] {A : L → ℝ → ℝ}
  {I J : Set ℝ}

variable {Z : C(L,Solenoidal Ω)} {F : C(L,Drive Ω T)} {G : C(L,Signals c T)}
  {M C : ℝ} {l : VelocityInterpolation Ω C}


/-- The compactness requirement only concerns the initial data,
forcing and normal amplitudes. The perturbation is unrestricted. -/
theorem weak_variation [CompactSpace L] (h : Domain Ω Γ) (hY : ProfileLift p Y)
    (hA : Continuous (fun z : L × ℝ => A z.1 z.2))
    (Z : C(L,Solenoidal Ω)) (F : C(L,Drive Ω T)) (G : C(L,Signals c T))
    {v : Signals c T × L → V Ω T} {W : Signals c T × L → ℝ → H Ω}
    (hw : ∀ z : Signals c T × L,
      Solution l 1 (Z z.2).val (fun t => A z.2 t • Y) (F z.2)
        (wallSignal h c T (G z.2 + z.1)) (v z) (W z))
    (hb : b ∈ Icc 0 T) : Continuous (fun z => W z b) := by
  obtain ⟨B,hB,hy,D,h₀,hD⟩ := JointWall.harmonic_family h hY hA T
  let S := fun z : Signals c T × L => wallSignal h c T (G z.2 + z.1)
  have hs : Continuous S := (wallSignal h c T).continuous.comp
    ((G.continuous.comp continuous_snd).add continuous_fst)
  apply continuous_iff_continuousAt.mpr
  intro q
  let R := max (max ‖(Z q.2).val‖ ‖F q.2‖) ‖S q‖
  obtain ⟨N,_,hN⟩ := data_stability h one_pos (hb.1.trans hb.2) l B R hB
  let e := fun z : Signals c T × L =>
    N * (‖(Z z.2).val-(Z q.2).val‖ + ‖F z.2-F q.2‖ + ‖S z-S q‖ + ‖D (z.2,q.2)‖)
  have hc : Continuous e := continuous_const.mul
    (((((Z.continuous.subtype_val.comp continuous_snd).sub continuous_const).norm.add
      ((F.continuous.comp continuous_snd).sub continuous_const).norm).add
      (JointWall.continuous_difference hs q)).add
      (D.continuous.comp (continuous_snd.prodMk continuous_const)).norm)
  have he : Tendsto e (𝓝 q) (𝓝 0) := by
    have hq : e q = 0 := by simp [e,h₀]
    rw [← hq]
    exact hc.tendsto q
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he
    (fun _ => dist_nonneg) (fun z => ?_)
  rw [dist_eq_norm]
  exact (le_add_of_nonneg_right (norm_nonneg (v z-v q))).trans
    (hN (hw z) (hw q) (hy z.2) (hy q.2) (hD _ _)
      ((le_max_left _ _).trans (le_max_left _ _))
      ((le_max_right _ _).trans (le_max_left _ _)) (le_max_right _ _) b hb)


theorem read_variation [CompactSpace L] (h : Domain Ω Γ) (hY : ProfileLift p Y)
    (hA : Continuous (fun z : L × ℝ => A z.1 z.2))
    (Z : C(L,Solenoidal Ω)) (F : C(L,Drive Ω T)) (G : C(L,Signals c T))
    (hb : 0 ≤ b) (ht : b < T) :
    ∃ R : C(Signals c T × L,Scalar Ω), ∀ (k : L) (g : Signals c T),
      JointWall.Idle b (A k) (G k + g) →
      JointWall.Reads h Y (Z k) (F k) (A k) (G k + g) (R (g,k)) := by
  obtain ⟨M,⟨l⟩⟩ := h.velocity_interpolation
  obtain ⟨B,hB,hy,_⟩ := JointWall.harmonic_family h hY hA T
  choose v W hw using fun z : Signals c T × L =>
    solve h one_pos (hb.trans_lt ht) l (Z z.2).property (hy z.2) hB (F z.2)
      (wallSignal_trace h (G z.2 + z.1))
  let U (z : Signals c T × L) : Solenoidal Ω :=
    ⟨W z b,JointWall.tangent (hw z) ⟨hb,ht.le⟩⟩
  have hu : Continuous U := (weak_variation h hY hA Z F G hw ⟨hb,ht.le⟩).subtype_mk _
  obtain ⟨S,hS⟩ := Reset.shifted_continuous h one_pos (sub_pos.mpr ht) hb le_rfl
    (show b + (0+(T-b)) ≤ T by rw [zero_add,add_sub_cancel])
  refine ⟨⟨fun z => S (U z,F z.2),
    S.continuous.comp (hu.prodMk (F.continuous.comp continuous_snd))⟩,?_⟩
  intro k g hi
  have hq := hS (U (g,k),F k)
  simp only [zero_add] at hq
  exact ⟨M,l,v (g,k),W (g,k),hw (g,k),
    JointWall.read_tail (hw (g,k)) hb ht hi (x := U (g,k)) rfl hq⟩

theorem read_tolerance [CompactSpace L] [T2Space L]
    (h : Domain Ω Γ) (hY : ProfileLift p Y)
    (hA : Continuous (fun z : L × ℝ => A z.1 z.2))
    (Z : C(L,Solenoidal Ω)) (F : C(L,Drive Ω T)) (G : C(L,Signals c T))
    (hb : 0 ≤ b) (ht : b < T) (hi : ∀ k, JointWall.Idle b (A k) (G k)) (hε : 0 < ε) :
    ∃ r > 0, ∀ k (g : Signals c T), JointWall.Idle b (A k) g → ‖g-G k‖ < r →
      ∀ q z, JointWall.Reads h Y (Z k) (F k) (A k) g q →
        JointWall.Reads h Y (Z k) (F k) (A k) (G k) z → ‖q-z‖ < ε := by
  obtain ⟨R,hR⟩ := read_variation h hY hA Z F G hb ht
  obtain ⟨r,hr,he⟩ := Metric.continuousAt_iff.mp (R.curry.continuous.continuousAt
    (x := 0)) ε hε
  refine ⟨r,hr,?_⟩
  intro k g hg hdist q z hq hz
  have h₁ := hR k (g-G k)
  have h₂ := hR k 0
  rw [add_sub_cancel] at h₁
  rw [add_zero] at h₂
  have hc : Continuous (A k) := hA.comp (continuous_const.prodMk continuous_id)
  rw [hq.unique (h₁ hg) hY hc (hb.trans ht.le),hz.unique (h₂ (hi k)) hY hc (hb.trans ht.le)]
  have hm := he (x := g-G k) (by rwa [dist_zero_right])
  rw [dist_eq_norm] at hm
  exact ((R.curry (g-G k)-R.curry 0).norm_coe_le_norm k).trans_lt hm

end SingleControl.Cone.Passive
