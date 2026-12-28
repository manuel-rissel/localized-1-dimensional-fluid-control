module

public import Boundary.InletMotion
public import Boundary.InletSigns
public import Boundary.StreamExtrema
public import Boundary.PulseEscape

/-!
# Escape from the closed inlet

For an interior label, a return to the wall is excluded by the sign
of the normal velocity. Continuity gives the weak exterior inequality
at the two endpoints. At any positive contact time the velocity points
strictly outwards, so even equality would force an earlier interior point.
The same argument applies on either side of a switch.
-/

@[expose] public noncomputable section

variable [spatialPair : LocalizedBoundary.GatePair]

namespace LocalizedBoundary
open Set Spatial Filter
open scoped Topology ContDiff

variable {Ω Γ : Set Plane} {c : Chart Ω Γ} {ψ φ : Plane → ℝ}

omit spatialPair in
private theorem reverse_curve (g : Extension.Flow (closure Ω) ψ) (x : Plane) (t : ℝ) :
    HasDerivAt (fun s => g.Φ (-s) x) (-g.Z (g.Φ (-t) x)) t := by
  simpa only [Function.comp_def,neg_smul,one_smul] using
    (g.curve x (-t)).scomp t (hasDerivAt_id' t).neg

omit spatialPair in
theorem paired_escape (ho : IsOpen Ω) (X : Extension.Flow (closure Ω) ψ)
    (Y : Extension.Flow (closure Ω) φ) (hx : PointsIn c X) (hy : PointsIn c Y)
    (hX : ∀ y ∈ Ioo (1:ℝ) 2, 0 < Transit.dot (c.n y 0,c.n y 1) (-X.Z (c.ξ y)))
    (hY : ∀ y ∈ Ioo (1:ℝ) 2, 0 < Transit.dot (c.n y 0,c.n y 1) (-Y.Z (c.ξ y))) :
    ∃ d : ℝ, 0 < d ∧ ∀ y ∈ Icc (1:ℝ) 2, ∀ a ∈ Icc (0:ℝ) d, ∀ b ∈ Icc (0:ℝ) d,
      0 < a+b → X.Φ (-b) (Y.Φ (-a) (c.ξ y)) ∉ closure Ω := by
  obtain ⟨d,hd,hwall⟩ := inlet_motion X Y hx hy
  have he (y : ℝ) (hy : y ∈ Ioo (1:ℝ) 2) (a : ℝ) (ha : a ∈ Icc (0:ℝ) d)
      (b : ℝ) (hb : b ∈ Icc (0:ℝ) d) (hp : 0 < a+b) :
      X.Φ (-b) (Y.Φ (-a) (c.ξ y)) ∉ closure Ω := by
    have h₀ : c.ξ y ∉ Ω := by
      have hw := c.wall (c.image (show y ∈ Ioo (0:ℝ) 5 from
        ⟨by linarith [hy.1],by linarith [hy.2]⟩))
      rw [ho.frontier_eq] at hw
      exact hw.2
    have h₁ : ∀ t ∈ Ioc 0 d, Y.Φ (-t) (c.ξ y) ∉ closure Ω := by
      refine outward_arc (c := c) (u := fun z => -Y.Z z) hY (reverse_curve Y (c.ξ y)) hd.le
        (by simpa only [neg_zero,Y.identity] using h₀) ?_
      intro t ht
      rcases ht.1.eq_or_lt with rfl | ht'
      · exact fun _ => by simpa only [neg_zero,Y.identity] using mem_image_of_mem c.ξ hy
      simpa only [neg_zero,X.identity] using hwall y (Ioo_subset_Icc_self hy) t ht 0
        (left_mem_Icc.mpr hd.le) (by linarith)
    rcases hb.1.eq_or_lt with rfl | hb'
    · rw [neg_zero,X.identity]
      exact h₁ a ⟨by linarith,ha.2⟩
    have h₂ : Y.Φ (-a) (c.ξ y) ∉ Ω := by
      rcases ha.1.eq_or_lt with rfl | ha'
      · simpa only [neg_zero,Y.identity] using h₀
      exact fun h => h₁ a ⟨ha',ha.2⟩ (subset_closure h)
    refine outward_arc (c := c) (u := fun z => -X.Z z) hX (reverse_curve X (Y.Φ (-a) (c.ξ y)))
      hd.le (by simpa only [neg_zero,X.identity] using h₂) ?_ b ⟨hb',hb.2⟩
    intro t ht hw
    by_cases h : 0 < a+t
    · exact hwall y (Ioo_subset_Icc_self hy) a ha t ht h hw
    have he : t = 0 := by linarith [ht.1,ha.1]
    have he' : a = 0 := by linarith [ht.1,ha.1]
    simpa only [he,he',neg_zero,X.identity,Y.identity] using mem_image_of_mem c.ξ hy
  refine ⟨d,hd,?_⟩
  intro y hy a ha b hb hab
  have hwe (s : ℝ) (hs : s ∈ Icc 0 d) (t : ℝ) (ht : t ∈ Icc 0 d) (hp : 0 < s+t) :
      X.Φ (-t) (Y.Φ (-s) (c.ξ y)) ∉ Ω := by
    let F (r : ℝ) := X.Φ (-t) (Y.Φ (-s) (c.ξ r))
    have hc : ContinuousAt F y :=
      X.joint.continuous.continuousAt.comp (continuousAt_const.prodMk_nhds
        (Y.joint.continuous.continuousAt.comp (continuousAt_const.prodMk_nhds
          (c.smooth.continuousOn.continuousAt (isOpen_Ioo.mem_nhds
            ⟨by linarith [hy.1],by linarith [hy.2]⟩)))))
    have hy' : y ∈ closure (Ioo (1:ℝ) 2) := by rwa [closure_Ioo (by norm_num : (1:ℝ) ≠ 2)]
    intro h
    have hmem : F ⁻¹' Ω ∈ 𝓝 y := hc.preimage_mem_nhds (ho.mem_nhds h)
    obtain ⟨z,hz,hz'⟩ := mem_closure_iff_nhds.mp hy' _ hmem
    exact he z hz' s hs t ht hp (subset_closure hz)
  rcases hb.1.eq_or_lt with rfl | hb'
  · rw [neg_zero,X.identity]
    refine outward_arc_pos (c := c) (u := fun z => -Y.Z z) hY (reverse_curve Y (c.ξ y))
      hd.le ?_ ?_ a ⟨by linarith,ha.2⟩
    · intro t ht
      simpa only [neg_zero,X.identity] using hwall y hy t ⟨ht.1.le,ht.2⟩ 0
        (left_mem_Icc.mpr hd.le) (by linarith [ht.1])
    intro t ht
    simpa only [neg_zero,X.identity] using hwe t ⟨ht.1.le,ht.2⟩ 0
      (left_mem_Icc.mpr hd.le) (by linarith [ht.1])
  refine outward_arc_pos (c := c) (u := fun z => -X.Z z) hX (reverse_curve X (Y.Φ (-a) (c.ξ y)))
    hd.le ?_ ?_ b ⟨hb',hb.2⟩
  · exact fun t ht => hwall y hy a ha t ⟨ht.1.le,ht.2⟩ (by linarith [ha.1,ht.1])
  exact fun t ht => hwe a ha t ⟨ht.1.le,ht.2⟩ (by linarith [ha.1,ht.1])

theorem HarmonicLifts.inlet_exit (w : HarmonicLifts c)
    (ht : ∀ y ∈ Ioo (0:ℝ) 5, vector (deriv c.ξ y) = c.rate y • turn (c.n y))
    (hp : c.WallPair) (hc : c.Embedded) :
    ∃ d : ℝ, 0 < d ∧ ∀ y ∈ Icc (1:ℝ) 2, ∀ a ∈ Icc (0:ℝ) d,
      ∀ b ∈ Icc (0:ℝ) d, 0 < a+b →
        (Pulse.firstFlow w).Φ (-b) ((Pulse.secondFlow w).Φ (-a) (c.ξ y)) ∉ closure Ω := by
  have hpt (s : Switched.Stream) (hs : s ∈ ({w.first,w.first.second w.mean.meanStream} :
      Set Switched.Stream)) (hl : s.Harmonic Ω) :
      PointsIn c (s.extend w.mean.dom.bounded.closure) := by
    intro y hy A hA
    have hi : y ∈ Ioo (0:ℝ) 5 := by rcases hy with rfl | rfl <;> constructor <;> norm_num
    rw [(s.extend w.mean.dom.bounded.closure).agree _ (frontier_subset_closure (c.wall (c.image hi)))]
    exact inlet_signs w.mean.dom ht s hl (w.extrema ht hp hc s hs) y hy A hA
  refine paired_escape w.mean.dom.isOpen _ _
    (hpt _ (by simp) w.first_trace.harmonic) (hpt _ (by simp) w.second_trace.harmonic) ?_ ?_
  · intro y hy
    have hi : y ∈ Ioo (0:ℝ) 5 := ⟨by linarith [hy.1],by linarith [hy.2]⟩
    have hg := GatePair.g_off y (by intro h; linarith [h.1,hy.2])
    rw [(Pulse.firstFlow w).agree _ (frontier_subset_closure (c.wall (c.image hi))),
      map_neg,w.first_trace.flux _ hi]
    simp only [GatePair.P₁,hg,zero_sub,neg_div,neg_neg]
    exact div_pos (GatePair.f_pos _ hy) (c.rate_pos y)
  intro y hy
  have hi : y ∈ Ioo (0:ℝ) 5 := ⟨by linarith [hy.1],by linarith [hy.2]⟩
  rw [(Pulse.secondFlow w).agree _ (frontier_subset_closure (c.wall (c.image hi))),
    map_neg,w.second_trace.flux _ hi]
  rw [(GatePair.inlet_flux y hy).2.1,neg_div,neg_neg]
  exact div_pos (mul_pos (zero_lt_one.trans (GatePair.ratio_mem _ hy).1)
    (GatePair.f_pos _ hy)) (c.rate_pos y)

theorem HarmonicLifts.escape (w : HarmonicLifts c)
    (ht : ∀ y ∈ Ioo (0:ℝ) 5, vector (deriv c.ξ y) = c.rate y • turn (c.n y))
    (hp : c.WallPair) (hc : c.Embedded) (l : VorticityLift c)
    {S : ℝ} {n : ℕ} (hS : 0 < S) (hn : 0 < n) :
    Escape Ω (pulseFlow w S n hS hn) S (fun t y => outgoing S n t * l.ζ y) := by
  exact pulse_escape w l hS hn (w.inlet_exit ht hp hc)

end LocalizedBoundary
