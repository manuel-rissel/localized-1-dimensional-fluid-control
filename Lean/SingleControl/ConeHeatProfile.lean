module
public import SingleControl.ConeHeatSlot
public import SingleControl.ConeFrameTerminal

/-! # From the prescribed arclength pair to solvable passive packets -/

@[expose] public noncomputable section
namespace SingleControl.Cone.Passive
open Set LocalizedBoundary LocalizedBoundary.Spatial MeasureTheory Filter Topology
open scoped InnerProductSpace ContDiff
open Planar.ArcControl SingleControl.Pulse SingleControl.Pulse.Cartesian
open SingleControl.Cone.Rough
set_option maxHeartbeats 600000

variable {Ω Γ : Set Plane} {Y : Plane → Plane} {φ : ℝ → ℝ}
section
variable {c : Arcs Ω Γ} {p : Densities c} {Y₀ : H Ω}

theorem field_of_profile (h : Domain Ω Γ) (a : ProfileLift p Y₀)
    (hy : ContDiff ℝ ∞ Y) (he : ⇑Y₀ =ᵐ[volume.restrict Ω] fun x => vector (Y x)) :
    ∃ M : Scalar Ω →L[ℝ] H Ω, Field M Y := by
  have hb : ∃ C : ℝ, ∀ᵐ x ∂volume.restrict Ω, ‖Y₀ x‖ ≤ C := by
    obtain ⟨C,hC⟩ := h.bounded.isCompact_closure.exists_bound_of_continuousOn
      (vectorEquiv.continuous.comp hy.continuous).continuousOn
    refine ⟨C,?_⟩
    filter_upwards [he,ae_restrict_mem h.isOpen.measurableSet] with x hx hm
    rw [hx]
    exact hC x (subset_closure hm)
  obtain ⟨M,ha⟩ := bounded_multiplier hb
  refine ⟨M,hy,⟨Y₀,ha,?_⟩,?_⟩
  · intro ψ hψ hk hs
    rw [gradTest,inner_ofTest,a.normal ψ hψ hk]
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro y hy
    have hf := c.frontier_mem h (y := y)
      (union_subset_union Ioo_subset_Icc_self Ioo_subset_Icc_self hy)
    have nz : c.ξ y ∉ tsupport ψ := by
      intro hm
      exact hf.2 (by rw [h.isOpen.interior_eq]; exact hs hm)
    rw [image_eq_zero_of_notMem_tsupport nz,zero_mul]
  · intro z
    filter_upwards [ha z,he] with x hz hy
    rw [hz,hy]

theorem extension (h : Domain Ω Γ) (hφ : SingleControl.Inlet.Trace c φ) :
    ∃ ζ : Plane → ℝ, ContDiff ℝ ∞ ζ ∧ (∀ y ∈ Ioo 0 c.L, ζ (c.ξ y) = φ y) ∧
      ∀ x ∈ frontier Ω, x ∉ c.ξ '' Ioo 0 c.L → ζ x = 0 := by
  obtain ⟨d,hd⟩ := c.aligned_chart h
  have hz (y : ℝ) (hy : y ∉ Icc (1:ℝ) 4) : Planar.InletProof.pull c φ y / c.L = 0 := by
    have hn : y ∉ Ioo (1:ℝ) 2 := fun hu => hy ⟨hu.1.le,by linarith [hu.2]⟩
    rw [Wall.pull_inlet_zero hφ y hn,zero_div]
  obtain ⟨ζ,hζ,hin,hout⟩ := d.extend_trace ((Wall.on_arcs hφ).pull_smooth.div_const c.L) hz
  refine ⟨ζ,hζ,?_,?_⟩
  · intro y hy
    let z := Planar.Wall.label c.L y
    have he : c.inletPos z = y := by
      simp only [z,Arcs.inletPos,Planar.Wall.label,add_sub_cancel_left]
      field_simp [c.pos.ne']
    have hm : z ∈ Ioo (1:ℝ) 2 := c.inlet_iff.mp (by rwa [he])
    have hm' : z ∈ Ioo (0:ℝ) 5 := ⟨by linarith [hm.1],by linarith [hm.2]⟩
    have hp := hin z hm'
    rw [hd.inlet z (Ioo_subset_Icc_self hm),Planar.InletProof.pull_inlet _ _ hm,he] at hp
    exact hp.trans (by field_simp [c.pos.ne'])
  · intro x hx hn
    by_cases hm : x ∈ d.ξ '' Ioo (0:ℝ) 5
    · obtain ⟨y,hy,rfl⟩ := hm
      have hn' : y ∉ Ioo (1:ℝ) 2 := fun hi =>
        hn ⟨_,c.inlet_iff.mpr hi,(hd.inlet y (Ioo_subset_Icc_self hi)).symm⟩
      rw [hin y hy,Wall.pull_inlet_zero hφ y hn',zero_div]
    exact (hout x hx hm).self_of_nhds
end


variable {L δ θ : ℝ} {f : Frame L} {A E : Set Plane} {c : Arcs (interior A) Γ}

private theorem reduce_period {X : Type} {g : ℝ → X} (hp : Function.Periodic g L)
    (hL : 0 < L) (s : ℝ) : g s = g (toIcoMod hL 0 s) := by
  have he := hp.zsmul (toIcoDiv hL 0 s) (toIcoMod hL 0 s)
  rw [toIcoMod_add_toIcoDiv_zsmul] at he
  exact he

theorem point_periodic (tube : Tube f A E δ) (h : Domain (interior A) Γ)
    {s t : ℝ} (hst : f.point s = f.point t) {g : ℝ → ℝ} (hp : Function.Periodic g L) :
    g s = g t := by
  obtain ⟨w⟩ := WallMotion.exists_motion h
  have hn : f.n s = f.n t := by
    apply vectorEquiv.injective
    rw [vectorEquiv_apply,vectorEquiv_apply,frame_normal tube w,frame_normal tube w,hst]
  let d := δ/2
  have hd : d ∈ Ioo 0 δ := ⟨half_pos tube.depth,half_lt_self tube.depth⟩
  have hm (r : ℝ) : (toIcoMod f.length 0 r,d) ∈ Pulse.Cartesian.strip L δ :=
    ⟨toIcoMod_mem_Ico' f.length r,hd⟩
  have he : f.chart (toIcoMod f.length 0 s) d = f.chart (toIcoMod f.length 0 t) d := by
    rw [reduce_label,reduce_label,Frame.chart,Frame.chart,hst,hn]
  have he' : toIcoMod f.length 0 s = toIcoMod f.length 0 t :=
    congrArg Prod.fst (tube.injective (hm s) (hm t) he)
  rw [reduce_period hp f.length s,reduce_period hp f.length t,he']

theorem full_extension_data (tube : Tube f A E δ) (h : Domain (interior A) Γ)
    (r : AlignedFrame f c θ) (hφ : SingleControl.Inlet.Trace c φ) :
    ∃ ζ : Plane → ℝ, ContDiff ℝ ∞ ζ ∧ (∀ s, ζ (f.point s) = fullTrace f θ φ s) ∧
      (∀ y ∈ Ioo 0 c.L, ζ (c.ξ y) = φ y) ∧
      ∀ x ∈ frontier (interior A), x ∉ c.ξ '' Ioo 0 c.L → ζ x = 0 := by
  obtain ⟨ζ,hζ,hin,hoff⟩ := extension h hφ
  refine ⟨ζ,hζ,fun s => ?_,hin,hoff⟩
  by_cases hi : f.point s ∈ c.ξ '' Ioo 0 c.L
  · obtain ⟨y,hy,he⟩ := hi
    have hp := (r.2 y (Ioo_subset_Icc_self hy)).1.trans he
    rw [← point_periodic tube h hp (fullTrace_periodic f θ φ),
      fullTrace_shift _ _ _ ⟨hy.1.le,hy.2.trans r.1⟩,← he,hin _ hy]
  have hx : f.point s ∈ frontier (interior A) := by
    rw [tube.wall_interior,tube.wall]
    exact mem_range_self _
  rw [hoff _ hx hi,fullTrace]
  symm
  apply hφ.off
  intro hy
  have hp : Function.Periodic (fun u => f.point (θ+u)) L := by
    intro u
    simpa only [← add_assoc] using f.period (θ+u)
  have he : f.point s = f.point (θ + toIcoMod f.length 0 (s-θ)) := by
    simpa only [add_sub_cancel] using reduce_period hp f.length (s-θ)
  exact hi ⟨_,hy,((r.2 _ (Ioo_subset_Icc_self hy)).1.symm.trans he.symm)⟩

theorem full_extension (tube : Tube f A E δ) (h : Domain (interior A) Γ)
    (r : AlignedFrame f c θ) (hφ : SingleControl.Inlet.Trace c φ) :
    ∃ ζ : Plane → ℝ, ContDiff ℝ ∞ ζ ∧ ∀ s, ζ (f.point s) = fullTrace f θ φ s := by
  obtain ⟨ζ,hζ,hw,_⟩ := full_extension_data tube h r hφ
  exact ⟨ζ,hζ,hw⟩

/-- The physical harmonic field and the prescribed inlet trace solve all
Cartesian packet problems simultaneously, for every finite list. -/
theorem profile_solvable (tube : Tube f A E δ) (h : Domain (interior A) Γ)
    (p : Densities c) (hφ : SingleControl.Inlet.Trace c φ) :
    ∃ (θ : ℝ) (Y₀ : H (interior A)) (Y : Plane → Plane)
      (M : Scalar (interior A) →L[ℝ] H (interior A)) (ζ : Plane → ℝ),
      AlignedFrame f c θ ∧ ProfileLift p Y₀ ∧ Field M Y ∧
      ⇑Y₀ =ᵐ[volume.restrict (interior A)] (fun x => vector (Y x)) ∧ InletFlux p Y ∧
      ContDiff ℝ ∞ ζ ∧ (∀ s, ζ (f.point s) = fullTrace f θ φ s) ∧
      ∀ (m : ℕ) (d : ListData m), Solvable f A Y d (fun _ => fullTrace f θ φ) δ := by
  obtain ⟨θ,Y₀,Y,r,a,hy,he,hf⟩ := profile_coordinates tube h p
  obtain ⟨M,hM⟩ := field_of_profile h a hy he
  obtain ⟨ζ,hζ,hw⟩ := full_extension tube h r hφ
  exact ⟨θ,Y₀,Y,M,ζ,r,a,hM,he,hf,hζ,hw,fun _ d => solvable tube h hM hζ hw d⟩

end SingleControl.Cone.Passive
