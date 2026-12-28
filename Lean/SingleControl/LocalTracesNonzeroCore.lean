module
public import SingleControl.ResetEvolutionAverage
public import SingleControl.InjectFinal
public import SingleControl.JointWallLocal

/-! # Local availability excludes a zero vorticity profile

With zero trace, zero body force and zero initial velocity, the tangential
field vanishes for every choice of normal amplitude. Local availability
would realize a nonzero injection arbitrarily accurately even in this case.
-/

@[expose] public noncomputable section
namespace SingleControl
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar.ArcControl SingleControl.Cone.Rough
open scoped ContDiff Topology

variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p : Densities c}
    {dom : Domain Ω Γ} {Y : H Ω} {φ α : ℝ → ℝ}

namespace JointWall
open SingleControl.Reset

private theorem zero_source (Ω : Set Plane) (D : ℝ) :
    Cone.Rough.source (wallMap Ω D 1) 0 0 = 0 :=
  (congrArg₂ (· + ·) (body Ω D).map_zero (wallMap Ω D 1).map_zero).trans (zero_add _)

private theorem zero_path {D M : ℝ} (l : VelocityInterpolation Ω M)
    (B : V Ω D →L[ℝ] Load Ω D) :
    Cone.Rough.WallPath l 1 0 B 0 0 0 (fun _ => 0) := by
  unfold Cone.Rough.WallPath
  have he := (congrArg₂ (· + ·) (zero_source Ω D) B.map_zero).trans (zero_add _)
  exact Eq.mpr (congrArg (fun F => Path l 1 0 0 F 0) he) (path_zero l 1 D)

private theorem zero_solution {D M : ℝ} (l : VelocityInterpolation Ω M)
    (hY : ProfileLift p Y) (hα : Continuous α) :
    Solution l 1 0 (fun t => α t • Y) 0 (wallSignal dom c D 0) 0 (fun _ => 0) := by
  have he : wallSignal dom c D 0 = 0 := (wallSignal dom c D).map_zero
  refine ⟨wallSignal_trace dom (0 : Signals c D), ?_⟩
  refine (hY.velocity dom hα D).elim ?_
  intro R hz
  refine (hz.2.transport hz.1 dom.isOpen).elim ?_
  intro L hL
  refine hL.elim ?_
  intro B hB
  refine ⟨L, B, hB.1, hB.2.1, ?_⟩
  exact Eq.mpr (congrArg (fun g => Cone.Rough.WallPath l 1 0 B 0 g 0 0) he) (zero_path l B)

private theorem zero_signal (c : Arcs Ω Γ) (α : ℝ → ℝ) (D : ℝ) :
    JointTrace c 0 α (0 : Signals c D) := by
  filter_upwards [Lp.coeFn_zero (BoundaryData c) 2 (time D)] with t ht
  rw [ht, Pi.zero_apply]
  filter_upwards [Lp.coeFn_zero ℝ 2 (Cone.Inlet.ds c)] with y hy
  rw [hy, Pi.zero_apply, mul_zero]

private theorem zero_force {s D T : ℝ} (hs : 0 ≤ s) (he : s + D ≤ T) :
    ⇑(0 : Drive Ω D) =ᵐ[time D] fun t => (0 : Drive Ω T) (s+t) := by
  filter_upwards [Lp.coeFn_zero (H Ω) 2 (time D),
    shift_ae hs he (Lp.coeFn_zero (H Ω) 2 (time T))] with t ht ht'
  rw [ht, ht']
  rfl

private theorem run_zero {a b T : ℝ} (ha : 0 ≤ a) (hb : b ≤ T)
    (hY : ProfileLift p Y) (hα : Continuous α) :
    Run dom c Y 0 a b (⇑(0 : Drive Ω T)) α (fun _ => 0) := by
  intro s D hs _ he
  obtain ⟨M, ⟨l⟩⟩ := dom.velocity_interpolation
  have hc : Continuous (fun t : ℝ => α (s+t)) :=
    hα.comp (continuous_const.add continuous_id)
  exact ⟨M, l, 0, 0, 0, zero_force (ha.trans hs) (he.trans hb),
    zero_signal c _ D, zero_solution l hY hc⟩

private theorem recover_zero {q : Scalar Ω} (h : val Ω (reconstruction dom.curl_bijective q) = 0) :
    q = 0 := by
  have he := val_injective dom.isOpen (h.trans (map_zero (val Ω)).symm)
  exact (reconstruction dom.curl_bijective).injective (he.trans (map_zero _).symm)

private theorem zero_endpoint {a b T : ℝ} (ha : 0 ≤ a) (hb : b ≤ T)
    (hY : ProfileLift p Y) (hα : Continuous α) {q : Scalar Ω}
    (h : Acts dom c Y 0 a b (⇑(0 : Drive Ω T)) α (recover dom 0) q) : q = 0 := by
  have hz : (recover dom 0).val = 0 := by
    change val Ω (reconstruction dom.curl_bijective 0) = 0
    rw [map_zero, map_zero]
  exact recover_zero (dom := dom) (h _ (run_zero ha hb hY hα) hz.symm).symm

/-- If the physical profile vanished, an injectable auxiliary trace would
have to give arbitrarily small terminal vorticity, for each fixed injection. -/
private theorem injection_empty {d : ℝ} {ψ : Plane → ℝ} (hY : ProfileLift p Y)
    (hi : Injectable dom c Y 0 ψ) (hd : 0 < d) (h1 : d < 1)
    (hα : ContDiff ℝ ∞ α) (hs : ∃ J : Set ℝ, IsCompact J ∧ J ⊆ Ioo 0 d ∧ tsupport α ⊆ J)
    {z : ℝ → Scalar Ω} {G : ℝ → H Ω}
    (hz : Injection.Vorticity dom d 0 (fun t => (0 : Drive Ω 1) (1-d+t))
      (fun t x => α t * ψ x) z G) {ε : ℝ} (he : 0 < ε) :
    ‖(0 : Scalar Ω) - z d‖ < ε := by
  have ha := sub_pos.mpr h1
  have ht : 1-d+d ≤ 1 := (sub_add_cancel 1 d).le
  obtain ⟨J, hJ, hj, hj'⟩ := hs
  obtain ⟨B, hB, Z, hZ⟩ := hi 1 (1-d) d 1 ε ha hd ht one_pos he Unit Unit
    (0 : C(Unit, Scalar Ω)) (0 : C(Unit, Drive Ω 1)) (fun _ => α) (fun _ => hα)
    ⟨J, hJ, hj, fun _ => hj'⟩
    (fun n => (hα.continuous_iteratedDeriv n (by simp)).comp continuous_snd)
  have hv := hZ () ()
  have hzero : Z ((), ()) = 0 :=
    zero_endpoint (T := 1) ha.le ht hY (hB.valid ()).smooth.continuous hv.1
  rw [← hzero]
  exact hv.2 z G hz

private theorem unit_velocity_pos (dom : Domain Ω Γ) :
    0 < ‖val Ω (reconstruction dom.curl_bijective (Reset.unit dom))‖ :=
  norm_pos_iff.mpr fun he => unit_ne dom (recover_zero (dom := dom) he)

private theorem regular_unit (dom : Domain Ω Γ) :
    Injection.Regular (LinearMap.toSpanSingleton ℝ (Scalar Ω) (Reset.unit dom)) := by
  intro y
  refine ⟨fun _ => y, continuousOn_const, ?_⟩
  change ⇑(y • Reset.unit dom) =ᵐ[volume.restrict Ω] (fun _ => y)
  filter_upwards [Lp.coeFn_smul y (Reset.unit dom), unit_ae dom] with x hx hu
  rw [hx, Pi.smul_apply, hu, smul_eq_mul, mul_one]

/-- Aim at constant curl one and use the norm of its reconstructed velocity
as a strict tolerance. Zero is within the allowed endpoint perturbation
and stays zero under the Hamiltonian pullback, violating this tolerance. -/
private theorem cannot_inject {ψ : Plane → ℝ} (dom : Domain Ω Γ) (hY : ProfileLift p Y)
    (hs : ContDiff ℝ ∞ ψ) (hn : ∀ x ∈ frontier Ω, 0 ≤ ψ x) (hp : ∃ x ∈ frontier Ω, ψ x ≠ 0)
    (hi : Injectable dom c Y 0 ψ) : False := by
  obtain ⟨θ, hθ, hsmall⟩ := Injection.simultaneous_injection dom hs hn hp
    (d := 1) one_pos (isCompact_singleton (x := (0 : Drive Ω 1))) (regular_unit dom)
    (isCompact_singleton (x := (1 : ℝ))) (η := 1) one_pos (unit_velocity_pos dom)
  obtain ⟨r, hr, hr', A, hA, _, ⟨J, hJ, hj, hj'⟩, _, f, _, g, _, _, _, hg, h⟩ :=
    hsmall.exists
  obtain ⟨z, G, hz, ht⟩ := h 1 (mem_singleton 1) (x := 0) (by rw [norm_zero]; exact hθ.le)
    0 (mem_singleton _)
  have he := injection_empty hY hi (pow_pos hr 2) hr' (hA 1) ⟨J, hJ, hj, hj' 1⟩ hz hθ
  have hbad := ht 0 he.le
  rw [(Grid.pull hg).map_zero, zero_sub, LinearMap.toSpanSingleton_apply_one,
    map_neg, map_neg, norm_neg] at hbad
  exact lt_irrefl _ hbad

/-- Even individual local availability at unit viscosity forces the
prescribed vorticity profile to be nonzero somewhere. -/
theorem LocalTraces.nonzero (h : LocalTraces dom c Y φ) (hY : ProfileLift p Y) :
    ∃ s, φ s ≠ 0 := by
  by_contra hn
  have he : φ = 0 := funext fun s => by_contra fun hs => hn ⟨s, hs⟩
  subst φ
  obtain ⟨ψ, hs, hv, hp, hi⟩ := h.injectable hY ⟨contDiff_const, fun _ _ => rfl⟩
  exact cannot_inject dom hY hs hv hp hi

end JointWall
end SingleControl
