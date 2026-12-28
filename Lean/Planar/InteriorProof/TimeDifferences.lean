module

public import Planar.InteriorProof.SteadyEstimate

/-! # Time differences along an unforced Euler orbit -/

@[expose] public noncomputable section
namespace Planar.Interior.Passage
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane}
set_option maxHeartbeats 1500000

variable {S s h : ℝ} {Y : Motion Ω} {dom : Domain Ω Γ}

def selfAdvection (Q : Data Ω) := Q.2.2.1 Q.1

def Unforced (dom : Domain Ω Γ) (Y : Motion Ω) : Prop :=
  ∀ t : ℝ, Y.q t ∈ valid dom ∧ Y.r t = -selfAdvection (Y.q t)

def SteadyDifference (Y : Motion Ω) (s : ℝ) : Prop :=
  ∀ t : ℝ, selfAdvection (Y.q (t-s) - Y.q t) = 0

theorem steady_zero (Y : Motion Ω) : SteadyDifference Y 0 := by
  intro t
  rw [sub_zero,sub_self]
  exact map_zero (0 : Scalar Ω →L[ℝ] Scalar Ω)

def Motion.shift (Y : Motion Ω) (t : ℝ) : Motion Ω where
  q u := Y.q (t+u)
  r u := Y.r (t+u)
  cont := Y.cont.comp (continuous_const.add continuous_id)
  slope := Y.slope.comp (continuous_const.add continuous_id)
  deriv u := (Y.deriv (t+u)).comp_const_add t u

theorem Unforced.shift (hy : Unforced dom Y) (t : ℝ) : Unforced dom (Y.shift t) :=
  fun u => hy (t+u)

theorem SteadyDifference.shift (hy : SteadyDifference Y s) (t : ℝ) :
    SteadyDifference (Y.shift t) s := by
  intro u
  change selfAdvection (Y.q (t+(u-s)) - Y.q (t+u)) = 0
  rw [← add_sub_assoc]
  exact hy (t+u)

/-- Integral representation of the first difference, continuous even at step zero. -/
def average (Y : Motion Ω) (h t : ℝ) : Scalar Ω :=
  ∫ u in (0:ℝ)..1, Y.r (t+u*h)

theorem average_continuous (Y : Motion Ω) :
    Continuous (Function.uncurry (average Y)) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun p : ℝ × ℝ => fun u => Y.r (p.2+u*p.1))
    (Y.slope.comp (continuous_fst.snd.add (continuous_snd.mul continuous_fst.fst))) 0 1

theorem average_zero (Y : Motion Ω) (t : ℝ) : average Y 0 t = Y.r t := by simp [average]

theorem average_eq (Y : Motion Ω) (hh : h ≠ 0) (t : ℝ) :
    h⁻¹ • ((Y.q (t+h)).1 - (Y.q t).1) = average Y h t := by
  let f := fun u : ℝ => (Y.q (t+u*h)).1
  have hd (u : ℝ) : HasDerivAt f (h • Y.r (t+u*h)) u := by
    have h' := (((hasDerivAt_id' u).mul_const h).const_add t)
    rw [one_mul] at h'
    exact (Y.deriv _).scomp u h'
  have hc : Continuous (fun u => h • Y.r (t+u*h)) :=
    (continuous_const (y := h)).smul (Y.slope.comp
      (continuous_const.add (continuous_id.mul continuous_const)))
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u)
    (hc.intervalIntegrable (0:ℝ) 1)
  simp only [intervalIntegral.integral_smul,f,one_mul,zero_mul,add_zero] at he
  rw [← he,inv_smul_smul₀ hh]
  rfl

/-- The response starting at Y(0) at time s is approximated by
Y(t−s) plus (t−s) times the first difference of Y. -/
def variation (Y : Motion Ω) (s h : ℝ) : Motion Ω where
  q t := Y.q (t-s) + (t-s) • (h⁻¹ • (Y.q (t+h) - Y.q t))
  r t := Y.r (t-s) + ((t-s) • (h⁻¹ • (Y.r (t+h) - Y.r t)) +
    h⁻¹ • ((Y.q (t+h)).1 - (Y.q t).1))
  cont := by
    have hn := Y.cont.comp (continuous_id.add (continuous_const (y := h)))
    exact (Y.cont.comp (continuous_id.sub continuous_const)).add
      ((continuous_id.sub continuous_const).smul
        ((continuous_const (y := h⁻¹)).smul (hn.sub Y.cont)))
  slope := by
    have hn := Y.slope.comp (continuous_id.add (continuous_const (y := h)))
    have hq := Y.cont.comp (continuous_id.add (continuous_const (y := h)))
    exact (Y.slope.comp (continuous_id.sub continuous_const)).add
      (((continuous_id.sub continuous_const).smul
        ((continuous_const (y := h⁻¹)).smul (hn.sub Y.slope))).add
        ((continuous_const (y := h⁻¹)).smul (hq.fst.sub Y.cont.fst)))
  deriv t := by
    have he := (((Y.deriv (t+h)).comp_add_const t h).sub (Y.deriv t)).const_smul h⁻¹
    have hd := ((hasDerivAt_id' t).sub_const s).smul he
    rw [one_smul] at hd
    exact ((Y.deriv (t-s)).comp_sub_const t s).add hd

theorem variation_valid (hy : Unforced dom Y) (s h t : ℝ) : (variation Y s h).q t ∈ valid dom :=
  (valid dom).add_mem (hy _).1 ((valid dom).smul_mem _ ((valid dom).smul_mem _
    ((valid dom).sub_mem (hy _).1 (hy _).1)))

end Planar.Interior.Passage
