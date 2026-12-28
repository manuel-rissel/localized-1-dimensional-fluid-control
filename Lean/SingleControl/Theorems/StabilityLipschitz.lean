module

public import SingleControl.Theorems.StabilityDrift
public import SingleControl.AppendixWallTrace

/-!
# Simultaneous stability of the rough wall equation

The path norm is the sum of the uniform solenoidal velocity norm and
the square-integrable spatial energy norm. The stability constant uses
a common drift bound and bounds on just one set of reference data.
-/

@[expose] public noncomputable section
namespace SingleControl.Cone.Rough
open Set MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial

variable {Ω Γ : Set Plane} {K ν T : ℝ} {l : VelocityInterpolation Ω K}
  {x : H Ω} {Z U : ℝ → H Ω} {w : V Ω T}
  {f : Lp (H Ω) 2 (time T)} {g : Lp (H1 Ω) 2 (time T)}

/-- Pointwise values of the energy trajectory are solenoidal even at
the endpoints, and agree with the spatial energy variable almost everywhere. -/
theorem Solution.values (a : Solution l ν x Z f g w U) :
    ContinuousOn U (Icc 0 T) ∧ U 0 = x ∧ (∀ t ∈ Icc 0 T, U t ∈ Solenoidal Ω) ∧
      U =ᵐ[time T] fun t => val Ω (w t) := by
  obtain ⟨_,_,_,_,_,p⟩ := a
  exact ⟨p.continuous,p.initial,p.tangent,p.agrees⟩

/-- The continuous solenoidal path, including its two endpoint values. -/
def Solution.trajectory (a : Solution l ν x Z f g w U) :
    C(Icc (0:ℝ) T, ↥(Solenoidal Ω)) :=
  ⟨fun t => ⟨U t,a.values.2.2.1 _ t.property⟩,a.values.1.domRestrict.subtype_mk _⟩

theorem Solution.trajectory_val (a : Solution l ν x Z f g w U) (t : Icc (0:ℝ) T) :
    (a.trajectory t).val = U t := rfl

/-- The simultaneous four-data estimate in the full path norm.
The last two inputs are the mixed drift norm and the trace-dual norm. -/
theorem data_lipschitz (dom : Domain Ω Γ) (hν : 0 < ν) (hT : 0 ≤ T)
    (l : VelocityInterpolation Ω K) (M R : ℝ) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {x y : H Ω} {Z Z' : ℝ → H Ω} {f f' : Lp (H Ω) 2 (time T)}
        {g g' : Lp (H1 Ω) 2 (time T)} {w v : V Ω T} {U W : ℝ → H Ω}
        (a : Solution l ν x Z f g w U) (b : Solution l ν y Z' f' g' v W)
        (hz : Velocity T M Z) (hz' : Velocity T M Z'),
        ‖y‖ ≤ R → ‖f'‖ ≤ R → ‖g'‖ ≤ R →
        ‖a.trajectory - b.trajectory‖ + ‖w-v‖ ≤
          C * (‖x-y‖ + ‖f-f'‖ + ‖hz.distanceProfile hz'‖ + ‖g-g'‖) := by
  obtain ⟨C,hC,h⟩ := data_stability dom hν hT l M R hM
  refine ⟨C,hC,?_⟩
  intro x y Z Z' f f' g g' w v U W a b hz hz' hy hf hg
  let D := C * (‖x-y‖ + ‖f-f'‖ + ‖hz.distanceProfile hz'‖ + ‖g-g'‖)
  have hp (t : Icc (0:ℝ) T) : ‖(a.trajectory - b.trajectory) t‖ ≤ D - ‖w-v‖ := by
    rw [le_sub_iff_add_le]
    unfold D
    rw [add_right_comm (‖x-y‖ + ‖f-f'‖)]
    exact h a b hz hz' (hz.distanceProfile_majorizes hz') hy hf hg t t.property
  have h₀ := (norm_nonneg _).trans (hp ⟨0,le_rfl,hT⟩)
  exact le_sub_iff_add_le.mp ((ContinuousMap.norm_le _ h₀).mpr hp)

end SingleControl.Cone.Rough

namespace SingleControl.AppendixWall
open Set MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Cone.Rough

private theorem unique_existence {Ω Γ : Set Plane} {ν T K : ℝ}
    (dom : Domain Ω Γ) (hν : 0 < ν) (hT : 0 < T) (l : VelocityInterpolation Ω K) :
    ∀ (x : Solenoidal Ω) (M : ℝ) (Z : ℝ → H Ω), 0 ≤ M → Velocity T M Z →
        ∀ (f : Lp (H Ω) 2 (time T)) (g : TraceData Ω T),
          ∃ (w : V Ω T) (U : ℝ → H Ω), Solution l ν x.val Z f g.val w U ∧
            ContinuousOn U (Icc 0 T) ∧ U 0 = x.val ∧ (∀ t ∈ Icc 0 T, U t ∈ Solenoidal Ω) ∧
            (U =ᵐ[time T] fun t => val Ω (w t)) ∧
            ∀ v W, Solution l ν x.val Z f g.val v W → EqOn U W (Icc 0 T) ∧ w = v := by
  intro x M Z hM hz f g
  refine (solve dom hν hT l x.property hz hM f g.property).elim ?_
  intro w hw
  refine hw.elim ?_
  intro U a
  exact ⟨w,U,a,a.values.1,a.values.2.1,a.values.2.2.1,a.values.2.2.2,
    fun _ _ h => a.unique h dom hν hz hM⟩

/-- A.4 with all four arguments allowed to vary. The domain supplies the
interpolation inequality used in the evolution. No initial or final gap
is needed for the energy-space conclusion. -/
theorem diag_simultaneous {Ω Γ : Set Plane} {ν T : ℝ}
    (dom : Domain Ω Γ) (hν : 0 < ν) (hT : 0 < T) :
    ∃ (K : ℝ) (l : VelocityInterpolation Ω K),
      (∀ (x : Solenoidal Ω) (M : ℝ) (Z : ℝ → H Ω), 0 ≤ M → Velocity T M Z →
        ∀ (f : Lp (H Ω) 2 (time T)) (g : TraceData Ω T),
          ∃ (w : V Ω T) (U : ℝ → H Ω), Solution l ν x.val Z f g.val w U ∧
            ContinuousOn U (Icc 0 T) ∧ U 0 = x.val ∧ (∀ t ∈ Icc 0 T, U t ∈ Solenoidal Ω) ∧
            (U =ᵐ[time T] fun t => val Ω (w t)) ∧
            ∀ v W, Solution l ν x.val Z f g.val v W → EqOn U W (Icc 0 T) ∧ w = v) ∧
      ∀ M R : ℝ, 0 ≤ M → ∃ C : ℝ, 0 < C ∧
        ∀ {x y : H Ω} {Z Z' : ℝ → H Ω} {f f' : Lp (H Ω) 2 (time T)}
          {g g' : Lp (H1 Ω) 2 (time T)} {w v : V Ω T} {U W : ℝ → H Ω}
          (a : Solution l ν x Z f g w U) (b : Solution l ν y Z' f' g' v W)
          (hz : Velocity T M Z) (hz' : Velocity T M Z'),
          ‖y‖ ≤ R → ‖f'‖ ≤ R → ‖g'‖ ≤ R →
          ‖a.trajectory - b.trajectory‖ + ‖w-v‖ ≤
            C * (‖x-y‖ + ‖f-f'‖ + ‖hz.distanceProfile hz'‖ + ‖g-g'‖) := by
  exact dom.velocity_interpolation.elim fun K hl => hl.elim fun l =>
    ⟨K,l,unique_existence dom hν hT l,data_lipschitz dom hν hT.le l⟩

end SingleControl.AppendixWall
