module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.Periodic.Rough

/-!
# Smooth targets at fixed mean and reduction to order one

Smooth approximation preserves a prescribed
finite-dimensional vector of continuous Sobolev observations by solving
on its effective range. We use that fact before the final short evolution.
The range argument adapts ControlFoundations.SobolevObservations (Apache-2.0)
from energy pairings to arbitrary continuous linear functionals.
-/

@[expose] public section
noncomputable section
namespace Planar.Periodic
open Set MeasureTheory FlowAnalysis ControlFoundations
open ControlFoundations.Registry
open ControlFoundations.SobolevObservations (H forget field forget_field variations inclusion
  inclusion_dense evaluate evaluate_realize target_sub_mem mean_eq_of_sub_mem)
open ControlFoundations.PhysicalObservations (physical mem_strong_iff)
open FlowAnalysis.RealSmoothSobolev (SmoothField realize smooth periodic)
open FlowAnalysis.PhysicalPhaseSpace (solenoidalFields)
open ControlFoundations.WeakGluing (join join_terminal)

attribute [local irreducible] TorusSobolev.HasOrder
set_option maxHeartbeats 1800000

variable {r m k : ℕ}

theorem order_inclusion (h : r ≤ m) :
    PeriodRealSobolev.subspace period_pos (m : ℝ) ≤ PeriodRealSobolev.subspace period_pos (r : ℝ) :=
  fun _ hu => SobolevScale.hasOrder_mono (show (r:ℝ) ≤ (m:ℝ) by exact_mod_cast h) hu

def lowerLinear (h : r ≤ m) : H m →ₗ[ℝ] H r :=
  (Submodule.inclusion (order_inclusion h)).restrictScalars ℝ

private theorem lowerLinear_val (h : r ≤ m) (v : H m) : (lowerLinear h v).val = v.val :=
  Submodule.coe_inclusion (order_inclusion h) v

/-- Lowering the order of a physical velocity preserves its L² class,
without multiplying the velocity by a factor of the period. -/
def lowerSpace (h : r ≤ m) : H m →L[ℝ] H r :=
  (lowerLinear h).mkContinuous 1 (fun u => by
    rw [one_mul]
    exact PhysicalSobolevLowering.lowerNat_norm_le r m h
      (PeriodRealSobolev.coordinate period_pos (m:ℝ) u))

private theorem forget_val (r : ℕ) (v : H r) : forget r v = v.val := rfl

private theorem lowerSpace_val (h : r ≤ m) (v : H m) : (lowerSpace h v).val = v.val := by
  rw [lowerSpace, LinearMap.mkContinuous_apply, lowerLinear_val]

theorem forget_lowerSpace (h : r ≤ m) (v : H m) :
    forget r (lowerSpace h v) = forget m v := by
  rw [forget_val, forget_val, lowerSpace_val]

theorem lowerSpace_mem (h : r ≤ m) (v : H m) (hv : v ∈ V m) :
    lowerSpace h v ∈ V r := by
  change Velocity (forget r (lowerSpace h v))
  rw [forget_lowerSpace]
  exact hv

def lowerV (h : r ≤ m) : V m →L[ℝ] V r :=
  (lowerSpace h).restrict (lowerSpace_mem h)

theorem forget_lower (h : r ≤ m) (v : V m) :
    forget r (lowerV h v).val = forget m v.val := forget_lowerSpace h v.val

theorem lower_norm_le (h : r ≤ m) (v : V m) : ‖lowerV h v‖ ≤ ‖v‖ :=
  PhysicalSobolevLowering.lowerNat_norm_le r m h
    (PeriodRealSobolev.coordinate period_pos (m:ℝ) v.val)

/-- A smooth divergence-free field in the unit coordinates represents
a real and weakly solenoidal velocity on the physical torus. -/
theorem physical_velocity {v : SmoothField} (hv : v ∈ solenoidalFields) :
    Velocity (physical v) := by
  refine ⟨ForcedWindow.physical_real v, (ForceProjection.project_iff _).mp ?_⟩
  apply (PeriodL2.pullback period_pos).injective
  rw [ForceProjection.pullback_project, ← PhysicalObservations.realization_realize 0]
  change TorusFourier.leray (PeriodRealSobolev.coordinate period_pos ((0:ℕ):ℝ)
    (PeriodRealSobolev.rescale period_pos ((0:ℕ):ℝ) (realize 0 v))).val =
    (PeriodRealSobolev.coordinate period_pos ((0:ℕ):ℝ)
      (PeriodRealSobolev.rescale period_pos ((0:ℕ):ℝ) (realize 0 v))).val
  rw [PeriodRealSobolev.coordinate_rescale]
  have hfix : TorusFourier.leray (realize 0 v).val = (realize 0 v).val :=
    TorusSolenoidal.leray_ofPeriodicPlanar_of_divergence_zero v (smooth v) (periodic v) hv
  exact ((TorusFourier.leray.restrictScalars ℝ).map_smul period (realize 0 v).val).trans
    (congrArg (fun z => period • z) hfix)

def smoothVelocity (r : ℕ) (v : SmoothField) (hv : v ∈ solenoidalFields) : V r :=
  ⟨field r v, by
    change Velocity (forget r (field r v))
    rw [forget_field]
    exact physical_velocity hv⟩

theorem smooth_underlying (r : ℕ) (v : SmoothField) (hv : v ∈ solenoidalFields) :
    forget r (smoothVelocity r v hv).val = physical v := forget_field r v

theorem lower_smooth (h : r ≤ m) (v : SmoothField) (hv : v ∈ solenoidalFields) :
    lowerV h (smoothVelocity m v hv) = smoothVelocity r v hv := by
  apply Subtype.ext
  apply Subtype.ext
  exact (forget_lower h (smoothVelocity m v hv)).trans ((smooth_underlying m v hv).trans
    (smooth_underlying r v hv).symm)

private theorem approximate_in_fiber {S X E : Type}
    [NormedAddCommGroup S] [NormedSpace ℝ S]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (i : S →L[ℝ] X) (hi : DenseRange i) (P : X →L[ℝ] E)
    (x : X) (ε : ℝ) (hε : 0 < ε) :
    ∃ s : S, P (i s) = P x ∧ ‖i s - x‖ < ε := by
  let Q := P.rangeRestrict
  have hQ : Function.Surjective Q := by
    intro p
    obtain ⟨z,hz⟩ := p.property
    exact ⟨z,Subtype.ext hz⟩
  obtain ⟨R,hR⟩ := Projection.exists_regular_lift i hi Q hQ
  obtain ⟨s,hs,he⟩ := Projection.regular_approximation i hi Q R hR x ε hε
  exact ⟨s,congrArg Subtype.val hs,he⟩

/-- The corrected target has the exact mean and all the exact observations,
including those that are continuous only in the higher-order norm. -/
theorem smooth_same_observations (v : V r) (L : V r →L[ℝ] (Fin k → ℝ))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ s : SmoothField, ∃ hs : s ∈ solenoidalFields,
      mean (physical s) = mean (forget r v.val) ∧
      L (smoothVelocity r s hs) = L v ∧ ‖smoothVelocity r s hs - v‖ < ε := by
  obtain ⟨b, hb, hm, _⟩ :=
    PhysicalObservations.exists_same_mean (forget r v.val) v.property 1 zero_lt_one
  obtain ⟨A,hA⟩ := extend_observation L
  let x : variations r := ⟨v.val - field r b,
    target_sub_mem (u := v.val) v.property b hb hm⟩
  let P := A.domRestrict (variations r)
  let i := inclusion (le_refl r)
  obtain ⟨s,hs,he⟩ := approximate_in_fiber i (inclusion_dense (le_refl r)) P x ε hε
  obtain ⟨w,hw,_,hwdef⟩ := (mem_strong_iff r s).mp s.property
  have hwphys : (i s : H r) = field r w := by
    change evaluate (le_refl r) (s : TorusSobolev.Sobolev _) = _
    rw [← hwdef,evaluate_realize]
  have heq : field r (b+w) - v.val = (i s : H r) - (x : H r) := by
    change field r (b+w) - v.val = (i s : H r) - (v.val-field r b)
    rw [hwphys,map_add]
    abel
  refine ⟨b+w,solenoidalFields.add_mem hb hw,?_,?_,?_⟩
  · rw [← forget_field r]
    apply mean_eq_of_sub_mem (y := v.val)
    rw [heq]
    exact (variations r).sub_mem (i s).property x.property
  · rw [← hA (smoothVelocity r (b+w) (solenoidalFields.add_mem hb hw)), ← hA v]
    change A (field r (b+w)) = A v.val
    rw [← sub_eq_zero, ← map_sub, heq, map_sub, sub_eq_zero]
    exact hs
  · change ‖field r (b+w) - v.val‖ < ε
    rw [heq]
    exact he

variable {W : C(Torus, Registry.Plane)} {ν T ε : ℝ} {x : L2} {f : ℝ → L2}

private theorem contraction_close {X Y : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (A : X →L[ℝ] Y) (hA : ∀ x, ‖A x‖ ≤ ‖x‖) {y w : X} {v : Y} {δ : ℝ}
    (he : ‖y-w‖ < δ) (hd : ‖A w-v‖ < δ) : ‖A y-v‖ < δ+δ := by
  have hlow := lt_of_le_of_lt (hA (y-w)) he
  rw [map_sub] at hlow
  have ht : ‖A y - v‖ ≤ ‖A y - A w‖ + ‖A w - v‖ := by
    simpa only [dist_eq_norm] using dist_triangle (A y) (A w) v
  exact ht.trans_lt (add_lt_add hlow hd)

/-- Transfer a single solution from a corrected regular target to the
original target. Both the control and the trajectory are unchanged. -/
theorem hits_of_close (hle : r ≤ m) (v : V r) (w : V m)
    (L : V r →L[ℝ] (Fin k → ℝ)) (hL : L (lowerV hle w) = L v)
    (hd : ‖lowerV hle w - v‖ < ε / 2 / period)
    (h : Hits W ν T (ε/2) f x w (L.comp (lowerV hle))) :
    Hits W ν T ε f x v L := by
  obtain ⟨α,hα,hk,hs,u,hu,y,hy,he,hp⟩ := h
  refine ⟨α,hα,hk,hs,u,hu,lowerV hle y,(forget_lower hle y).trans hy,?_,
    (show L (lowerV hle y) = L (lowerV hle w) from hp).trans hL⟩
  rw [← hy,← map_sub,SobolevObservations.hsNorm_eq] at he
  rw [← hy,← forget_lower hle y,← map_sub,SobolevObservations.hsNorm_eq]
  have he' : ‖y-w‖ < ε / 2 / period := by
    rw [lt_div_iff₀ period_pos, mul_comm]
    exact he
  have hfin := contraction_close (lowerV hle) (lower_norm_le hle) he' hd
  rw [show ε / 2 / period + ε / 2 / period = ε / period by ring] at hfin
  rw [mul_comm]
  exact (lt_div_iff₀ period_pos).mp hfin

/-- It suffices to study reachability at
order r = 1, an H² initial state, and a smooth target. Both the length
of the interval and the squared force integral have a prescribed bound. -/
def ShortOrderOne (W : C(Torus, Registry.Plane)) (ρ : ℝ) : Prop :=
  ∀ ν T ε : ℝ, 0 < ν → 0 < T → T < ρ → 0 < ε → ∀ k : ℕ, 1 ≤ k →
  ∀ f : ℝ → L2, MemL2Hs 0 T f →
  (∀ᵐ t ∂volume.restrict (Icc 0 T), IsReal (f t)) →
  (∀ t, IsWeaklySolenoidal (f t)) → ¬ RegularTail T f →
  (∫ t in (0:ℝ)..T, hsNorm 0 (f t) ^ 2) < ρ →
  ∀ x : L2, Velocity x → MemHs 2 x →
  ∀ s : SmoothField, ∀ hs : s ∈ solenoidalFields,
  mean (physical s) = mean x + (∫ t in (0:ℝ)..T, mean (f t)) →
  ∀ L : V 1 →L[ℝ] (Fin k → ℝ), Hits W ν T ε f x (smoothVelocity 1 s hs) L

theorem prepend {a δ : ℝ} {u : ℝ → L2} (ha : 0 < a) (hδ : 0 < δ)
    (hu : Solution ν a x f u) {v : V r} {L : V r →L[ℝ] (Fin k → ℝ)}
    (h : Hits W ν δ ε (fun t => f (a+t)) (u a) v L) : Hits W ν (a+δ) ε f x v L := by
  obtain ⟨α, hc, hk, hs, U, hU, y, hy, he, hL⟩ := h
  obtain ⟨β, hβ, hβ', hsup, hjoin⟩ := join_scalar ha hδ hu W hc hk hs hU
  refine ⟨β, hβ, hβ', hsup.trans (Ioo_subset_Ioo_left ha.le), join a u U, hjoin, y, ?_, ?_, hL⟩
  · rw [join_terminal a δ hδ, hy]
  · rw [join_terminal a δ hδ]
    exact he

/-- The same bound works for every viscosity, tolerance, and finite
observation space. The initial part of the velocity is left uncontrolled. -/
theorem short_iff_low {ρ : ℝ} (hρ : 0 < ρ) :
    ShortOrderOne W ρ ↔ LowOrderReachability W := by
  constructor
  · intro h ν T ε hν hT hε r k hr hk f hf hreal hsol htail x hx v hm L
    obtain ⟨a, δ, ha, hδ, rfl, hshort, hf', hr', hcost, u, hu, hx', h2, hm'⟩ :=
      late_switch hν hT hx hf hreal hρ
    obtain ⟨s, hs, hsm, hp, hd⟩ :=
      smooth_same_observations v L (ε / 2 / period) (div_pos (half_pos hε) period_pos)
    have hw := h ν δ (ε/2) hν hδ hshort (half_pos hε) k hk _ hf' hr'
      (fun t => hsol (a+t)) (no_regular_tail_shift htail ha rfl) hcost (u a) hx' h2 s hs
      (hsm.trans (hm.trans hm'.symm)) (L.comp (lowerV hr))
    exact prepend ha hδ hu (hits_of_close hr v (smoothVelocity 1 s hs) L
      (by rw [lower_smooth]; exact hp) (by rw [lower_smooth]; exact hd) hw)
  · intro h ν T ε hν hT _ hε k hk f hf hr hsol htail _ x hx _ s hs hm L
    exact h ν T ε hν hT hε 1 k le_rfl hk f hf hr hsol htail x hx (smoothVelocity 1 s hs)
      (by rw [smooth_underlying]; exact hm) L

/-- Equivalence for the actual localized three-vortex profile. No new
profile is introduced when changing regularity or shortening the time. -/
theorem short_chart_reduction {ω : Set Torus} (z : ℝ × ℝ) {b : ℝ} (hb : 0 < b)
    (hsmall : 10 * b < 1) (hl : ControlRegionGeometry.localizationSet z b ⊆
      (PeriodGeometry.torusScale period_pos) ⁻¹' ω) {ρ : ℝ} (hρ : 0 < ρ) :
    AllOrders (ScalarForcing.field z hb) ↔ ShortOrderOne (ScalarForcing.field z hb) ρ :=
  (chart_reduction z hb hsmall hl).trans (short_iff_low hρ).symm

theorem periodic_reduction {ω : Set Torus} (hω : IsOpen ω) (hne : ω.Nonempty) :
    ∃ W : C(Torus, Registry.Plane), ScalarForcing.IsProfile ω W ∧
      ∀ ρ : ℝ, 0 < ρ → (AllOrders W ↔ ShortOrderOne W ρ) := by
  let σ := PeriodGeometry.torusScale period_pos
  have hopen : IsOpen (σ ⁻¹' ω) := hω.preimage σ.continuous
  have hn : (σ ⁻¹' ω).Nonempty := by
    obtain ⟨p,hp⟩ := hne
    exact ⟨σ.symm p, by simpa only [mem_preimage, σ.apply_symm_apply] using hp⟩
  obtain ⟨z,b,hb,hs,hl⟩ := ControlRegionGeometry.exists_localized_scale hopen hn
  exact ⟨ScalarForcing.field z hb, ScalarForcing.profile z hb hs hl,
    fun _ hρ => short_chart_reduction z hb hs hl hρ⟩

end Planar.Periodic
