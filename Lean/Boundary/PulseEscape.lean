module

public import Boundary.PulseTrack
public import Boundary.TrackSafe
public import Boundary.VorticityLift

/-!
# Uniform escape after a reversal pulse

Start at normalized time 1+r, with r in [0,1]. During a further interval
of length at most one the two backward displacements depend only on r
and the elapsed time. Their sum is strictly positive at every positive
elapsed time, even if the interval crosses the last switch. Consequently
a single compact rectangle of time and wall coordinates gives a uniform
distance from the fluid at the end of the interval.
-/

@[expose] public noncomputable section

variable [spatialPair : LocalizedBoundary.GatePair]

namespace LocalizedBoundary
open Set Spatial Switched Pulse Metric

variable {Ω Γ : Set Plane} {c : Chart Ω Γ}
namespace Pulse

private def reversal (D r u : ℝ) := D * (travel (r+u) - travel r)
private def retreat (D r u : ℝ) := D * travel (r+u-1)

omit spatialPair in
private theorem small_returns {D d : ℝ} (hD : 0 < D) (hd : 0 < d) :
    ∃ τ ∈ Ioc (0:ℝ) 1, ∀ r ∈ Icc (0:ℝ) 1, ∀ u ∈ Ioc (0:ℝ) τ,
      reversal D r u ∈ Icc 0 d ∧ retreat D r u ∈ Icc 0 d ∧
        0 < reversal D r u + retreat D r u := by
  have hc : UniformContinuousOn travel (Icc (-1) 2) :=
    isCompact_Icc.uniformContinuousOn_of_continuous travel_continuous.continuousOn
  obtain ⟨δ,hδ,h⟩ := uniformContinuousOn_iff_le.mp hc (d/D) (div_pos hd hD)
  refine ⟨min 1 δ,⟨lt_min one_pos hδ,min_le_left _ _⟩,?_⟩
  rintro r hr u ⟨hu,hu'⟩
  obtain ⟨hu1,huδ⟩ := le_min_iff.mp hu'
  have upper (a b : ℝ) (ha : a ∈ Icc (-1:ℝ) 2) (hb : b ∈ Icc (-1:ℝ) 2)
      (he : a-b = u) : D * (travel a - travel b) ≤ d := by
    have hl := h a ha b hb (by rwa [Real.dist_eq,he,abs_of_pos hu])
    rw [Real.dist_eq] at hl
    exact (le_div_iff₀' hD).mp ((le_abs_self _).trans hl)
  have ha : reversal D r u ≤ d :=
    upper (r+u) r (by constructor <;> linarith [hr.1,hr.2])
      (by constructor <;> linarith [hr.1,hr.2]) (by ring)
  have hb : retreat D r u ≤ d := by
    have hs : travel (r-1) = 0 := displacement_left Profiles.ρ_support.subset (by linarith [hr.2])
    simpa only [retreat,hs,sub_zero] using upper (r+u-1) (r-1)
      (by constructor <;> linarith [hr.1,hr.2]) (by constructor <;> linarith [hr.1,hr.2]) (by ring)
  rcases le_or_gt (r+u) 1 with hru | hru
  · have h₁ : 0 < reversal D r u := mul_pos hD (sub_pos.mpr
      (travel_strict hr ⟨by linarith [hr.1],hru⟩ (by linarith)))
    have h₂ : retreat D r u = 0 := by
      have he : travel (r+u-1) = 0 := displacement_left Profiles.ρ_support.subset
        (sub_nonpos.mpr hru)
      rw [retreat,he,mul_zero]
    exact ⟨⟨h₁.le,ha⟩,⟨h₂.ge,hb⟩,by rwa [h₂,add_zero]⟩
  · have h₁ : 0 ≤ reversal D r u := by
      have he : travel (r+u) = 5/4 :=
        displacement_right Profiles.ρ_support.subset Profiles.ρ_mass hru.le
      rw [reversal,he]
      exact mul_nonneg hD.le (sub_nonneg.mpr (travel_range hr).2)
    have h₂ : 0 < retreat D r u := by
      apply mul_pos hD
      rw [← travel_zero]
      exact travel_strict (left_mem_Icc.mpr zero_le_one)
        ⟨by linarith,by linarith [hr.2]⟩ (by linarith)
    exact ⟨⟨h₁,ha⟩,⟨h₂.le,hb⟩,add_pos_of_nonneg_of_pos h₁ h₂⟩

variable (w : HarmonicLifts c)

private def afterReturn (D r u : ℝ) (x : Plane) :=
  (firstFlow w).Φ (-retreat D r u) ((secondFlow w).Φ (-reversal D r u) x)

private theorem return_distance {D τ : ℝ}
    (h : ∀ r ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (1:ℝ) 2,
      afterReturn w D r τ (c.ξ y) ∉ closure Ω) :
    ∃ m : ℝ, 0 < m ∧ ∀ r ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (1:ℝ) 2,
      m ≤ infDist (afterReturn w D r τ (c.ξ y)) (closure Ω) := by
  let K := Icc (0:ℝ) 1 ×ˢ Icc (1:ℝ) 2
  have hk : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have ha : Continuous (fun r => reversal D r τ) :=
    continuous_const.mul ((travel_continuous.comp
      (continuous_id.add continuous_const)).sub travel_continuous)
  have hb : Continuous (fun r => retreat D r τ) :=
    continuous_const.mul (travel_continuous.comp ((continuous_id.add continuous_const).sub
      continuous_const))
  have hξ : ContinuousOn (fun p : Plane => c.ξ p.2) K :=
    c.smooth.continuousOn.comp continuous_snd.continuousOn
      (fun _ hp => Icc_subset_Ioo (by norm_num) (by norm_num) hp.2)
  have hf : ContinuousOn (fun p : Plane => afterReturn w D p.1 τ (c.ξ p.2)) K :=
    (firstFlow w).joint.continuous.comp_continuousOn
      ((hb.comp continuous_fst).neg.continuousOn.prodMk
        ((secondFlow w).joint.continuous.comp_continuousOn
          ((ha.comp continuous_fst).neg.continuousOn.prodMk hξ)))
  have hg := (continuous_infDist_pt (closure Ω)).comp_continuousOn hf
  obtain ⟨m,hm,hl⟩ := hk.exists_forall_le' hg (a := 0) (fun p hp =>
    (isClosed_closure.notMem_iff_infDist_pos w.mean.dom.nonempty.closure).mp
      (h p.1 hp.1 p.2 hp.2))
  exact ⟨m,hm,fun r hr y hy => hl (r,y) ⟨hr,hy⟩⟩

private theorem after_return {S : ℝ} {n j : ℕ} (hS : 0 < S) (hn : 0 < n) (hj : j < n)
    {r u : ℝ} (hr : r ∈ Icc (0:ℝ) 1) (hu : u ∈ Icc (0:ℝ) 1) (x : Plane) :
    let s := cycleTime S S 1 n j (1+r)
    (pulseFlow w S n hS hn).move s (s + S/n/3 * u) x =
      afterReturn w (S/n/5) r u x := by
  intro s
  let g := pulseFlow w S n hS hn
  let γ := fun z => g.move s (cycleTime S S 1 n j z) x
  have tr := pulse_track w hS hn s x j hj
  have h₂ (v : ℝ) (hv : v ∈ Icc (0:ℝ) 1) :
      γ (1+v) = (secondFlow w).Φ (-(S/n/5)*travel v) (γ 1) := tr.second v hv
  have h₃ (v : ℝ) (hv : v ∈ Icc (0:ℝ) 1) :
      γ (2+v) = (firstFlow w).Φ (-(S/n/5)*travel v) (γ 2) := tr.third v hv
  have hstart : γ (1+r) = x := g.identity s x
  have step (v : ℝ) (hv : v ∈ Icc (0:ℝ) 1) :
      γ (1+v) = (secondFlow w).Φ (-(S/n/5 * (travel v - travel r))) x := by
    rw [h₂ v hv,← hstart,h₂ r hr,← (secondFlow w).group,
      show -(S/n/5 * (travel v - travel r)) + -(S/n/5)*travel r = -(S/n/5)*travel v by ring]
  have htime : s + S/n/3 * u = cycleTime S S 1 n j (1+(r+u)) := by
    unfold s cycleTime
    ring
  rw [htime]
  change γ (1+(r+u)) = _
  unfold afterReturn reversal retreat
  rcases le_total (r+u) 1 with h | h
  · have h0 : travel (r+u-1) = 0 :=
      displacement_left Profiles.ρ_support.subset (sub_nonpos.mpr h)
    rw [h0,mul_zero,neg_zero,(firstFlow w).identity]
    exact step _ ⟨add_nonneg hr.1 hu.1,h⟩
  · have he : travel (r+u) = travel 1 :=
      (displacement_right Profiles.ρ_support.subset Profiles.ρ_mass h).trans travel_one.symm
    have h1 := step 1 (right_mem_Icc.mpr zero_le_one)
    rw [one_add_one_eq_two] at h1
    rw [show 1+(r+u) = 2+(r+u-1) by ring,
      h₃ _ ⟨by linarith,by linarith [hr.2,hu.2]⟩,h1,he,neg_mul]

end Pulse

theorem active_reversal (l : VorticityLift c) {S : ℝ} {n : ℕ}
    (hS : 0 < S) (hn : 0 < n) {s : ℝ} {x : Plane}
    (hs : s ∈ Icc 0 S) (hx : x ∈ frontier Ω) (hne : outgoing S n s * l.ζ x ≠ 0) :
    ∃ j < n, ∃ r ∈ Icc (0:ℝ) 1, ∃ y ∈ Icc (1:ℝ) 2,
      s = cycleTime S S 1 n j (1+r) ∧ x = c.ξ y := by
  obtain ⟨ho,hl⟩ := mul_ne_zero_iff.mp hne
  obtain ⟨j,hj,z,hz,rfl⟩ := cover_cycles hS hn hs
  rw [outgoing_cycle hS hj hz] at ho
  have hρ : Profiles.ρ (z-1) ≠ 0 := fun he => ho (by rw [he,mul_zero,zero_div])
  have hw : x ∈ c.ξ '' Icc (1:ℝ) 4 := by_contra fun h => hl (l.outer x hx h)
  obtain ⟨y,hy,rfl⟩ := hw
  have hy' : y ∈ Ioo (1:ℝ) 2 := by
    by_contra h
    apply hl
    rw [l.inlet y (Icc_subset_Ioo (by norm_num) (by norm_num) hy),GatePair.trace_off y h,zero_div]
  refine ⟨j,hj,z-1,Ioo_subset_Icc_self (Profiles.ρ_support.subset hρ),
    y,Ioo_subset_Icc_self hy',?_,rfl⟩
  rw [add_sub_cancel]

theorem pulse_escape (w : HarmonicLifts c) (l : VorticityLift c) {S : ℝ} {n : ℕ}
    (hS : 0 < S) (hn : 0 < n)
    (h : ∃ d : ℝ, 0 < d ∧ ∀ y ∈ Icc (1:ℝ) 2, ∀ a ∈ Icc (0:ℝ) d,
      ∀ b ∈ Icc (0:ℝ) d, 0 < a+b →
        (firstFlow w).Φ (-b) ((secondFlow w).Φ (-a) (c.ξ y)) ∉ closure Ω) :
    Escape Ω (pulseFlow w S n hS hn) S (fun t y => outgoing S n t * l.ζ y) := by
  obtain ⟨d,hd,hout⟩ := h
  have hD : 0 < S/n/5 := by positivity
  obtain ⟨τ,hτ,hret⟩ := small_returns hD hd
  have he (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) (y : ℝ) (hy : y ∈ Icc (1:ℝ) 2)
      (u : ℝ) (hu : u ∈ Ioc 0 τ) : afterReturn w (S/n/5) r u (c.ξ y) ∉ closure Ω := by
    obtain ⟨ha,hb,hpos⟩ := hret r hr u hu
    exact hout y hy _ ha _ hb hpos
  obtain ⟨m,hm,hsep⟩ := return_distance w (fun r hr y hy => he r hr y hy τ ⟨hτ.1,le_rfl⟩)
  have hstep : 0 < S/n/3 := by positivity
  refine ⟨S/n/3 * τ,m,mul_pos hstep hτ.1,hm,?_⟩
  intro s hs x hx hne
  obtain ⟨j,hj,r,hr,y,hy,rfl,rfl⟩ := active_reversal l hS hn hs hx hne
  let s := cycleTime S S 1 n j (1+r)
  have hflow (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) :
      (pulseFlow w S n hS hn).move s (s + S/n/3 * u) (c.ξ y) =
        afterReturn w (S/n/5) r u (c.ξ y) :=
    after_return w hS hn hj hr hu _
  refine ⟨?_,?_,?_⟩
  · have ht : 1+(r+τ) ∈ Icc (0:ℝ) 3 :=
      ⟨by linarith [hr.1,hτ.1],by linarith [hr.2,hτ.2]⟩
    have htime : s + S/n/3 * τ = cycleTime S S 1 n j (1+(r+τ)) := by
      unfold s cycleTime
      ring
    exact htime.trans_le (cycleTime_mem hS one_pos S hj ht).2
  · intro t ht
    rcases ht.1.eq_or_lt with rfl | hlt
    · rw [(pulseFlow w S n hS hn).identity]
      exact fun h => hx.2 (w.mean.dom.isOpen.interior_eq.symm ▸ h)
    let u := (t-s)/(S/n/3)
    have hu : u ∈ Ioc 0 τ := by
      refine ⟨div_pos (sub_pos.mpr hlt) hstep,(div_le_iff₀' hstep).mpr ?_⟩
      exact sub_le_iff_le_add'.mpr ht.2
    have ht' : t = s + S/n/3 * u := by
      unfold u
      rw [mul_div_cancel₀ _ hstep.ne',add_sub_cancel]
    rw [ht',hflow u ⟨hu.1.le,hu.2.trans hτ.2⟩]
    exact fun h => he r hr y hy u hu (subset_closure h)
  · rw [hflow τ ⟨hτ.1.le,hτ.2⟩]
    exact hsep r hr y hy

end LocalizedBoundary
