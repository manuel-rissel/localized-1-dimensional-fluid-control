module
public import SingleControl.ConeSubinterval

/-! # Agreement from an energy initial value after a free prefix -/

@[expose] public noncomputable section
namespace SingleControl.Cone.Rough
open Set LocalizedBoundary LocalizedBoundary.Spatial MeasureTheory Filter Topology
open scoped InnerProductSpace
set_option maxHeartbeats 480000
variable {Ω Γ : Set Plane} {h : Domain Ω Γ} {T K ν s D M : ℝ}
  {l : VelocityInterpolation Ω K} {x : H Ω}
  {U Z Y : ℝ → H Ω} {w : V Ω T} {v : V Ω D} {F : Load Ω T} {G : Load Ω D}
  {L : ℝ → Scalar Ω →L[ℝ] H Ω}
  {B : V Ω T →L[ℝ] Load Ω T} {C : V Ω D →L[ℝ] Load Ω D}
  {f : Lp (H Ω) 2 (time T)} {f' : Lp (H Ω) 2 (time D)}
  {g : Lp (H1 Ω) 2 (time T)} {g' : Lp (H1 Ω) 2 (time D)}
open Planar.ArcControl Planar.WallData
variable {Q : Type*} [TopologicalSpace Q] {d : Data Q} {p : Q}
  {N φ : ℝ → Plane → ℝ} {c : Arcs Ω Γ}

/-- A direct specification of the physical smooth trace on a shifted
interval. Only the arclength values of the trace enter. -/
def ShiftedTrace (h : Domain Ω Γ) (c : Arcs Ω Γ) (s D : ℝ)
    (φ : ℝ → Plane → ℝ) (g : Lp (H1 Ω) 2 (time T)) : Prop :=
  ∀ᵐ t ∂time D, ∃ q : BoundaryData c,
    ⇑q =ᵐ[Inlet.ds c] φ t ∘ c.ξ ∧ g (s+t) = insertion h c q

theorem ShiftedTrace.signal (a : ShiftedTrace h c s D φ g) (hd : d.Realizes h p D N φ)
    {b : Signals c D} (hb : ∀ᵐ t ∂time D, ⇑(b t) =ᵐ[Inlet.ds c] d.g p t ∘ c.ξ) :
    ⇑(wallSignal h c D b) =ᵐ[time D] fun t => g (s+t) := by
  filter_upwards [a,hb,wallSignal_ae h b,ae_restrict_mem measurableSet_Icc] with t ht h₁ h₂ h₃
  obtain ⟨q,hq,hg⟩ := ht
  refine h₂.trans ((congrArg (insertion h c) (show b t = q from ?_)).trans hg.symm)
  apply Lp.ext
  filter_upwards [h₁,hq,ae_restrict_mem (μ := (volume : Measure ℝ))
    (show MeasurableSet (Planar.ArcControl.region c) from
      measurableSet_Ioo.union measurableSet_Ioo)] with y hy hy' hy''
  exact hy.trans ((hd.scalar t h₃ (c.frontier_mem h
    (union_subset_union Ioo_subset_Icc_self Ioo_subset_Icc_self hy''))).trans hy'.symm)

private theorem transport_free {b : ℝ} {y : H Ω} {F : ℝ → H Ω}
    (hb : b = s) (hy : y = x) (hf : F = f)
    (ha : ∃ r : EnergyVelocity Ω ν b y F, r.U = U ∧ r.w = w) :
    ∃ r : EnergyVelocity Ω ν s x f, r.U = U ∧ r.w = w := by
  subst b y F
  exact ha

theorem Solution.free_prefix (a : Solution l ν x Z f g w U)
    (hs : 0 ≤ s) (he : s ≤ T) (hz : ∀ᵐ t ∂time s, Z t = 0) (hg : ∀ᵐ t ∂time s, g t = 0) :
    ∃ r : EnergyVelocity Ω ν s x f, r.U = U ∧ r.w = w := by
  have hi : U 0 = x := by
    refine a.2.elim ?_
    intro L hl
    refine hl.elim ?_
    intro B hb
    exact Path.initial (F := source (wallMap Ω T ν) f g+B w) hb.2.2
  refine transport_free (F := fun t => f (0+t)) (sub_zero s) hi
    (funext fun t => congrArg (⇑f) (zero_add t)) ?_
  simpa only [zero_add] using a.restart le_rfl hs he hz hg

/-- Smooth physical inputs after an arbitrary positive free prefix.
The initial velocity need only be in the energy space. At the join
the strong initial curl is recovered from the continuous velocity. -/
theorem Solution.physical (a : Solution l ν x Z f g w U)
    (hd : d.Realizes h p D N φ) (ho : ∀ᵐ t ∂time D, OnWall c (φ t))
    (hν : 0 < ν) (hs : 0 < s) (hD : 0 < D) (he : s+D ≤ T)
    (hz : ∀ᵐ t ∂time s, Z t = 0) (hg : ∀ᵐ t ∂time s, g t = 0)
    (hy : normalPart (d.fields h p).U =ᵐ[time D] fun t => Z (s+t))
    (htr : ShiftedTrace h c s D φ g) :
    (∃ r : EnergyVelocity Ω ν s x f, r.U = U ∧ r.w = w) ∧
      val Ω (strongValue Ω (U s)) = U s ∧
      ∃ r R u, Planar.WallData.Solution h ν D (fun t => f (s+t)) N φ
        (curl Ω (strongValue Ω (U s))) r R u ∧
        (∀ t ∈ Icc 0 D, (u t).val 0 = U (s+t) + normalPart (d.fields h p).U t) ∧
        (fun t => w (s+t)) =ᵐ[time D] fun t => reconstruction h.curl_bijective (r t) := by
  have hsT := (le_add_of_nonneg_right hD.le).trans he
  have hs' := (a.smoothing h hν le_rfl hs.le hsT hz hg).1 s ⟨hs,le_rfl⟩
  refine ⟨a.free_prefix hs.le hsT hz hg,hs',?_⟩
  refine (smooth_family c d D).elim ?_
  intro G hG
  refine (data_field d h p D).elim ?_
  intro M hm
  refine (shift_Lp hs.le he f).elim ?_
  intro f' hf
  refine (a.shift h.isOpen hs.le he hm.2 hy hf (htr.signal hd (hG.2 p))).elim ?_
  intro v hv
  have hi : val Ω (reconstruction h.curl_bijective (curl Ω (strongValue Ω (U s)))) = U s := by
    rw [reconstruction_curl,hs']
  have ha := smooth_inputs hd ho (hG.2 p) hν hD hf (curl Ω (strongValue Ω (U s))) l
  refine ha.1.elim ?_
  intro r hr
  refine hr.elim ?_
  intro R hR
  refine hR.elim ?_
  intro u hu
  have hsol := ha.2.2 r R u v (fun t => U (s+t)) hu (hi.symm ▸ hv.2)
  exact ⟨r,R,u,hu,hsol.1,hv.1.symm.trans hsol.2⟩
end SingleControl.Cone.Rough
