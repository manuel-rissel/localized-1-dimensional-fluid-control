module
public import SingleControl.ConeAgreement
public import Planar.WallData.Solution

/-! # Arclength coordinates for the scalar Green formula -/

@[expose] public noncomputable section
namespace SingleControl.Cone.Rough
open Set LocalizedBoundary LocalizedBoundary.Spatial MeasureTheory Filter Topology
open scoped InnerProductSpace ContDiff
set_option maxHeartbeats 540000
open Planar.ArcControl
variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {h : Domain Ω Γ}
  {d : Chart Ω (frontier Ω)} {φ : Plane → ℝ} {q : BoundaryData c}

/-- The boundary restriction vanishes outside the two physical arcs. -/
def OnWall (c : Arcs Ω Γ) (φ : Plane → ℝ) : Prop :=
  ∀ x ∈ frontier Ω, x ∉ c.ξ '' Planar.ArcControl.region c → φ x = 0

theorem image_labels (hd : c.Aligned d) :
    c.ξ '' Planar.ArcControl.region c ⊆ d.ξ '' (Ioo (1:ℝ) 2 ∪ Ioo 3 4) := by
  rintro _ ⟨s,hs,rfl⟩
  rcases hs with h₁ | h₂
  · let y := 1 + s/c.L
    have he : c.inletPos y = s := by
      simp only [Arcs.inletPos,y,add_sub_cancel_left]
      field_simp [c.pos.ne']
    have hy := c.inlet_iff.mp (he.symm ▸ h₁)
    exact ⟨y,Or.inl hy,(hd.inlet y (Ioo_subset_Icc_self hy)).trans (congrArg c.ξ he)⟩
  · let y := 3 + (s-c.d)/(c.e-c.d)
    have he : c.outletPos y = s := by
      simp only [Arcs.outletPos,y,add_sub_cancel_left]
      rw [mul_div_cancel₀ _ (sub_pos.mpr c.length_pos).ne',add_sub_cancel]
    have hy := c.outlet_iff.mp (he.symm ▸ h₂)
    exact ⟨y,Or.inr hy,(hd.outlet y (Ioo_subset_Icc_self hy)).trans (congrArg c.ξ he)⟩

private theorem scaled_normal (hd : c.Aligned d) {u : ℝ → ℝ} {v y : ℝ}
    (hy : y ∈ Ioo (0:ℝ) 5) (hu : u y ∈ Icc 0 c.L ∪ Icc c.d c.e)
    (he : d.ξ =ᶠ[𝓝 y] c.ξ ∘ u) (hv : HasDerivAt u v y) :
    d.rate y • d.n y = v • c.n (u y) := by
  have hdv := ((c.smooth.differentiable (by simp) _).hasDerivAt.scomp y hv).deriv
  have ht := hd.oriented y hy
  rw [he.deriv_eq,hdv,Arc.vector_smul,c.oriented _ hu,← map_smul,← map_smul] at ht
  apply PiLp.ext
  intro i
  fin_cases i
  · simpa using congrArg (fun x : Vec => x 1) ht.symm
  · simpa using congrArg (fun x : Vec => x 0) ht.symm

theorem inlet_normal (hd : c.Aligned d) {y : ℝ} (hy : y ∈ Ioo (1:ℝ) 2) :
    d.rate y • d.n y = c.L • c.n (c.inletPos y) := by
  refine scaled_normal hd (u := c.inletPos) ⟨by linarith [hy.1],by linarith [hy.2]⟩
    (Or.inl (c.inlet_mem (Ioo_subset_Icc_self hy))) ?_ ?_
  · filter_upwards [isOpen_Ioo.mem_nhds hy] with z hz using hd.inlet z (Ioo_subset_Icc_self hz)
  unfold Arcs.inletPos
  simpa only [mul_one] using (((hasDerivAt_id' y).sub_const 1).const_mul c.L)

theorem outlet_normal (hd : c.Aligned d) {y : ℝ} (hy : y ∈ Ioo (3:ℝ) 4) :
    d.rate y • d.n y = (c.e-c.d) • c.n (c.outletPos y) := by
  refine scaled_normal hd (u := c.outletPos) ⟨by linarith [hy.1],by linarith [hy.2]⟩
    (Or.inr (c.outlet_mem (Ioo_subset_Icc_self hy))) ?_ ?_
  · filter_upwards [isOpen_Ioo.mem_nhds hy] with z hz using hd.outlet z (Ioo_subset_Icc_self hz)
  unfold Arcs.outletPos
  simpa only [mul_one] using ((((hasDerivAt_id' y).sub_const 3).const_mul (c.e-c.d)).const_add c.d)

def normalDensity (d : Chart Ω (frontier Ω)) (φ : Plane → ℝ) (i : Fin 2) :=
  (Ioo (0:ℝ) 5).indicator (fun y => φ (d.ξ y) * (d.rate y * d.n y i))

theorem density_eq (d : Chart Ω (frontier Ω)) (φ : Plane → ℝ) (i : Fin 2)
    {y : ℝ} (hy : y ∈ Ioo (0:ℝ) 5) :
    normalDensity d φ i y = φ (d.ξ y) * (d.rate y * d.n y i) :=
  indicator_of_mem hy _

theorem density_continuous (d : Chart Ω (frontier Ω)) (hφ : Continuous φ) (i : Fin 2) :
    ContinuousOn (normalDensity d φ i) (Ioo 0 5) := by
  have hn := ((PiLp.proj 2 (fun _ : Fin 2 => ℝ) i : Vec →L[ℝ] ℝ).continuous.comp_continuousOn
    d.normal_smooth.continuousOn)
  exact ((hφ.comp_continuousOn d.smooth.continuousOn).mul
    (d.rate_smooth.continuous.continuousOn.mul hn)).congr (fun _ => density_eq d φ i)

theorem label_subset : Ioo (1:ℝ) 2 ∪ Ioo 3 4 ⊆ Icc (1:ℝ) 4 :=
  union_subset (Ioo_subset_Icc_self.trans (Icc_subset_Icc le_rfl (by norm_num)))
    (Ioo_subset_Icc_self.trans (Icc_subset_Icc (by norm_num) le_rfl))

theorem label_open : Icc (1:ℝ) 4 ⊆ Ioo (0:ℝ) 5 :=
  Icc_subset_Ioo (by norm_num) (by norm_num)

theorem density_off (hd : c.Aligned d) (ho : OnWall c φ) (i : Fin 2) (y : ℝ)
    (hy : y ∉ Ioo (1:ℝ) 2 ∪ Ioo 3 4) : normalDensity d φ i y = 0 := by
  by_cases hx : y ∈ Ioo (0:ℝ) 5
  · have he : φ (d.ξ y) = 0 := by
      refine ho _ (d.image hx) ?_
      intro hm
      obtain ⟨z,hz,he⟩ := image_labels hd hm
      exact hy (d.inj (label_open (label_subset hz)) hx he ▸ hz)
    rw [density_eq d φ i hx,he,zero_mul]
  exact indicator_of_notMem hx _

theorem density_integral (hd : c.Aligned d) (ho : OnWall c φ) (hφ : Continuous φ)
    (i : Fin 2) {ψ : Plane → ℝ} (hψ : Continuous ψ) :
    (∫ y in Ioo (0:ℝ) 5, ψ (d.ξ y) * normalDensity d φ i y) =
      ∫ y in Planar.ArcControl.region c, ψ (c.ξ y) * c.n y i * φ (c.ξ y) := by
  let a (y : ℝ) := ψ (d.ξ y) * normalDensity d φ i y
  let b (y : ℝ) := ψ (c.ξ y) * c.n y i * φ (c.ξ y)
  have ha : IntegrableOn a (Icc (1:ℝ) 4) :=
    (((hψ.comp_continuousOn d.smooth.continuousOn).mul
      (density_continuous d hφ i)).mono label_open).integrableOn_compact isCompact_Icc
  have hb : Continuous b := ((hψ.comp c.smooth.continuous).mul
    ((PiLp.proj 2 (fun _ : Fin 2 => ℝ) i : Vec →L[ℝ] ℝ).continuous.comp
      c.regular.continuous)).mul (hφ.comp c.smooth.continuous)
  have hj : Disjoint (Ioo (1:ℝ) 2) (Ioo 3 4) :=
    disjoint_left.mpr fun _ hx hy => by linarith [hx.2,hy.1]
  have hk : Disjoint (Ioo (0:ℝ) c.L) (Ioo c.d c.e) :=
    disjoint_left.mpr fun _ hx hy => c.gap.not_ge (hy.1.trans hx.2).le
  have he (y : ℝ) (hy : y ∉ Ioo (1:ℝ) 2 ∪ Ioo 3 4) : a y = 0 := by
    unfold a
    rw [density_off hd ho i y hy,mul_zero]
  change (∫ y in Ioo (0:ℝ) 5, a y) = ∫ y in Planar.ArcControl.region c, b y
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun y hy => he y (mt (fun h => label_open (label_subset h)) hy)),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero he,
    setIntegral_union hj measurableSet_Ioo (ha.mono_set (subset_union_left.trans label_subset))
      (ha.mono_set (subset_union_right.trans label_subset)),
    Planar.ArcControl.region,setIntegral_union hk measurableSet_Ioo
      ((hb.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self)
      ((hb.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self),
    inlet_labels,outlet_labels,← integral_const_mul,← integral_const_mul]
  apply congrArg₂ (· + ·)
  · apply setIntegral_congr_fun measurableSet_Ioo
    intro y hy
    have hn : d.rate y * d.n y i = c.L * c.n (c.inletPos y) i :=
      congrArg (fun v : Vec => v i) (inlet_normal hd hy)
    unfold a b
    rw [density_eq d φ i (label_open (label_subset (Or.inl hy))),hd.inlet y (Ioo_subset_Icc_self hy),hn]
    ring
  · apply setIntegral_congr_fun measurableSet_Ioo
    intro y hy
    have hn : d.rate y * d.n y i = (c.e-c.d) * c.n (c.outletPos y) i :=
      congrArg (fun v : Vec => v i) (outlet_normal hd hy)
    unfold a b
    rw [density_eq d φ i (label_open (label_subset (Or.inr hy))),hd.outlet y (Ioo_subset_Icc_self hy),hn]
    ring
end SingleControl.Cone.Rough
