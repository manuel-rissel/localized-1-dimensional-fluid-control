module
public import SingleControl.ConeScalarInput
public import SingleControl.PulseLoad

/-! # Pointwise normal of the one-profile lift on the inlet -/

@[expose] public noncomputable section
namespace SingleControl.Cone.Rough
open Set LocalizedBoundary LocalizedBoundary.Spatial MeasureTheory Filter Topology
open scoped InnerProductSpace ContDiff
set_option maxHeartbeats 600000
open Planar.ArcControl
variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p : Densities c}
  {d : Chart Ω (frontier Ω)} {Y : H Ω} {φ : ℝ → ℝ}

private theorem scaled_dot {y : ℝ} (hd : c.Aligned d) (hy : y ∈ Ioo (1:ℝ) 2)
    (x : Plane) :
    d.rate y * Transit.dot (d.n y 0,d.n y 1) x =
      c.L * Transit.dot (c.n (c.inletPos y) 0,c.n (c.inletPos y) 1) x := by
  have he (i : Fin 2) : d.rate y * d.n y i = c.L * c.n (c.inletPos y) i :=
    congrArg (fun v : Vec => v i) (inlet_normal hd hy)
  change d.rate y * (d.n y 0 * x.1 + d.n y 1 * x.2) =
    c.L * (c.n (c.inletPos y) 0 * x.1 + c.n (c.inletPos y) 1 * x.2)
  rw [mul_add,mul_add,← mul_assoc,← mul_assoc _ _ x.2,he,he,mul_assoc,mul_assoc]

private def liftField [GatePair] (w : HarmonicLifts d) :=
  Extension.field (w.first.second w.mean.meanStream).ψ

private theorem second_flux (p : Densities c) (hφ : SingleControl.Inlet.Trace c φ)
    (hne : ∃ y, φ y ≠ 0) (hd : c.Aligned d)
    (w : @HarmonicLifts (Wall.pair p hφ hne) _ _ d) (s : ℝ) (hs : s ∈ Ioo 0 c.L) :
    Transit.dot (c.n s 0,c.n s 1)
      ((2/3:ℝ) • @liftField _ _ (Wall.pair p hφ hne) w (c.ξ s)) = -p.u s := by
  let pa : GatePair := Wall.pair p hφ hne
  let y := 1+s/c.L
  have he : c.inletPos y = s := by
    simp only [Arcs.inletPos,y,add_sub_cancel_left]
    field_simp [c.pos.ne']
  have hy := c.inlet_iff.mp (he.symm ▸ hs)
  have hy' : y ∈ Ioo (0:ℝ) 5 := label_open (label_subset (Or.inl hy))
  have ho : @GatePair.g p.gates y = 0 :=
    @GatePair.g_off p.gates y (fun h => by linarith [h.1,hy.2])
  let V := Extension.field (w.first.second w.mean.meanStream).ψ
  have hq := scaled_dot hd hy (V (d.ξ y))
  have hf : Transit.dot (d.n y 0,d.n y 1) (V (d.ξ y)) =
      (3/2 * (@GatePair.g p.gates y - c.L * p.u (c.inletPos y))) / d.rate y :=
    w.second_trace.flux y hy'
  rw [hf,mul_div_cancel₀ _ (d.rate_pos y).ne',ho,hd.inlet _ (Ioo_subset_Icc_self hy),he] at hq
  rw [map_smul,smul_eq_mul]
  apply mul_left_cancel₀ c.pos.ne'
  change c.L * (2/3 * Transit.dot _ (V _)) = _
  rw [mul_left_comm,← hq]
  ring

/-- A smooth representative in physical Cartesian coordinates, with
its exact inlet flux at each label. -/
theorem ProfileLift.cartesian (a : ProfileLift p Y) (h : Domain Ω Γ) :
    ∃ V : Plane → Plane, ContDiff ℝ ∞ V ∧
      ⇑Y =ᵐ[volume.restrict Ω] (fun x => vector (V x)) ∧
      ∀ y ∈ Ioo 0 c.L, Transit.dot (c.n y 0,c.n y 1) (V (c.ξ y)) = -p.u y := by
  have hφ : SingleControl.Inlet.Trace c p.u := ⟨p.smooth_u,p.in_off⟩
  have hne : ∃ y, p.u y ≠ 0 := by
    obtain ⟨y,h₀,h₁⟩ := exists_between c.pos
    exact ⟨y,(p.in_pos _ ⟨h₀,h₁⟩).ne'⟩
  let pa : GatePair := Wall.pair p hφ hne
  obtain ⟨d,hd⟩ := c.aligned_chart h
  have h' := domain_whole_wall h
  obtain ⟨w⟩ := h'.harmonic_lifts h'.dirichlet_solver hd.oriented hd.embedded
  obtain ⟨j⟩ := w.trace_lifts h' hd.oriented
  have hy := a.unique (profile_lift p hφ hne hd j) h
  subst Y
  let m := w.first.second w.mean.meanStream
  refine ⟨fun x => (2/3:ℝ) • Extension.field m.ψ x,
    (Extension.field_smooth m.smooth).const_smul _,?_,second_flux p hφ hne hd w⟩
  filter_upwards [j.second_ae,Lp.coeFn_smul (2/3:ℝ) (j.velocity.second.val 0)] with x hx he
  exact he.trans ((congrArg ((2/3:ℝ) • ·) hx).trans (Arc.vector_smul _ _).symm)
end SingleControl.Cone.Rough
