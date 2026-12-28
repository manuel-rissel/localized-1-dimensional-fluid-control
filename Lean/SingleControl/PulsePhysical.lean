module

public import SingleControl.PulseCoefficients
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Rescaling the physical passive equation

In a slot ending at e the amplitude, time increment and inward depth
are rescaled by ρ, ρ² and ρ respectively. The equation below is written
in physical collar coordinates before this rescaling.
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Cylinder
open Set Real Filter Topology MeasureTheory

variable {b a r : ℝ → ℝ} {L δ B ρ t s z e : ℝ} {u : Field}

def clock (e ρ t : ℝ) := e + ρ^2*(t-1)
def phase (e ρ t : ℝ) := 1 + (t-e)/ρ^2

lemma clock_phase (e t : ℝ) (hρ : 0 < ρ) : phase e ρ (clock e ρ t) = t := by
  unfold phase clock
  field_simp
  ring

def scaled (u : Field) (e ρ : ℝ) : Field :=
  fun t s z => ρ * u (clock e ρ t) s (ρ*z)

def Jet.scaled (j : Jet u (2*δ) (clock e ρ t) s (ρ*z)) (hρ : 0 < ρ) :
    Jet (Cylinder.scaled u e ρ) (2*(δ/ρ)) t s z where
  time := ρ * (j.time * ρ^2)
  tangent := fun x => ρ * j.tangent x
  normal := fun y => ρ * (j.normal (ρ*y) * ρ)
  ss := ρ * j.ss
  zz := ρ * (j.zz * ρ * ρ)
  dt := by
    have h : HasDerivAt (clock e ρ) (ρ^2) t := by
      simpa only [mul_one] using! (((hasDerivAt_id' t).sub_const 1).const_mul (ρ^2)).const_add e
    exact (j.dt.comp t h).const_mul ρ
  ds x := (j.ds x).const_mul ρ
  dz y hy := by
    have h : ρ*y ∈ Ioo 0 (2*δ) := by
      refine ⟨mul_pos hρ hy.1,?_⟩
      have h' := hy.2
      rw [← mul_div_assoc] at h'
      rw [mul_comm]
      exact (lt_div_iff₀ hρ).mp h'
    have h' : HasDerivAt (fun x => ρ*x) ρ y := by simpa using (hasDerivAt_id' y).const_mul ρ
    exact ((j.dz _ h).comp y h').const_mul ρ
  dss := j.dss.const_mul ρ
  dzz := by
    have h : HasDerivAt (fun x => ρ*x) ρ z := by simpa using (hasDerivAt_id' z).const_mul ρ
    exact ((j.dzz.comp z h).mul_const ρ).const_mul ρ

lemma Jet.scaled_res (g : Geometry r δ B) (b : ℝ → ℝ)
    (j : Jet u (2*δ) (clock e ρ t) s (ρ*z)) (hρ : 0 < ρ) :
    (j.scaled hρ).res (g.α ρ s z) (g.β b ρ t s z) (g.γ b ρ t s z) =
      ρ^3 * j.res (g.diffusion s (ρ*z))
        (g.tangent s (ρ*z) - b t / ρ * g.U s (ρ*z))
        (g.normal s (ρ*z) - b t / ρ * g.V s (ρ*z)) := by
  simp only [Jet.res,Jet.scaled,Geometry.α,Geometry.β,Geometry.γ]
  field_simp

/-- Classical physical passive equation in a collar, with the outer
trace bounded at the imposed amplitude scale. -/
structure PassiveSlot (g : Geometry r δ B) (u : Field) (b a : ℝ → ℝ) (L e ρ : ℝ) : Prop where
  cont : ContinuousOn (fun p : ℝ × ℝ × ℝ => u p.1 p.2.1 p.2.2)
    (Icc (e-ρ^2) e ×ˢ univ ×ˢ Icc 0 (2*δ))
  periodic : ∀ q ∈ Icc (e-ρ^2) e, ∀ d ∈ Icc 0 (2*δ), Function.Periodic (fun x => u q x d) L
  init : ∀ x, ∀ d ∈ Icc 0 (2*δ), u (e-ρ^2) x d = 0
  wall : ∀ q ∈ Icc (e-ρ^2) e, ∀ x, u q x 0 = a x / ρ * b (phase e ρ q)
  outer : ∀ q ∈ Icc (e-ρ^2) e, ∀ x, |u q x (2*δ)| ≤ B / ρ
  pde : ∀ q ∈ Ioo (e-ρ^2) e, ∀ x, ∀ d ∈ Ioo 0 (2*δ), ∃ j : Jet u (2*δ) q x d,
    j.res (g.diffusion x d)
      (g.tangent x d - b (phase e ρ q) / ρ * g.U x d)
      (g.normal x d - b (phase e ρ q) / ρ * g.V x d) = 0

lemma time_mem (e ρ : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    clock e ρ t ∈ Icc (e-ρ^2) e := by
  unfold clock
  constructor <;> nlinarith [mul_nonneg (sq_nonneg ρ) ht.1,
    mul_le_of_le_one_right (sq_nonneg ρ) ht.2]

lemma depth_mem (hρ : 0 < ρ) (hz : z ∈ Icc 0 (2*(δ/ρ))) : ρ*z ∈ Icc 0 (2*δ) := by
  refine ⟨mul_nonneg hρ.le hz.1,?_⟩
  have h := hz.2
  rw [← mul_div_assoc] at h
  rw [mul_comm]
  exact (le_div_iff₀ hρ).mp h

theorem PassiveSlot.packet {g : Geometry r δ B} (h : PassiveSlot g u b a L e ρ)
    (hρ : 0 < ρ) (h₁ : ρ ≤ 1) (hB : 0 ≤ B)
    (ha : ∀ s, |a s| ≤ B) (hb : ∀ t ∈ Icc (0:ℝ) 1, |b t| ≤ B) :
    Packet (scaled u e ρ) b a r (2*(δ/ρ)) L (B+B^2) ρ where
  nn := by positivity
  valid := by
    constructor
    · let f := fun p : ℝ × ℝ × ℝ => (clock e ρ p.1,p.2.1,ρ*p.2.2)
      have hf : Continuous f := by unfold f clock; fun_prop
      exact continuousOn_const.mul (h.cont.comp hf.continuousOn
        (fun _ hp => ⟨time_mem e ρ hp.1,mem_univ _,depth_mem hρ hp.2.2⟩))
    · intro q hq y hy x
      exact congrArg (ρ * ·) (h.periodic _ (time_mem e ρ hq) _ (depth_mem hρ hy) x)
  init x y hy := by
    rw [scaled,show clock e ρ 0 = e-ρ^2 by unfold clock; ring,h.init x _ (depth_mem hρ hy),mul_zero]
  wall q hq x := by
    rw [scaled,mul_zero,h.wall _ (time_mem e ρ hq) x,clock_phase e q hρ]
    field_simp
  inner q hq x := by
    rw [abs_mul]
    exact (mul_le_mul (ha x) (hb q hq) (abs_nonneg _) hB).trans (by nlinarith)
  outer q hq x := by
    rw [scaled,show ρ*(2*(δ/ρ)) = 2*δ by field_simp,abs_mul,abs_of_pos hρ]
    have hh := (le_div_iff₀ hρ).mp (h.outer _ (time_mem e ρ hq) x)
    linarith [sq_nonneg B]
  pde q hq x y hy := by
    have ht : clock e ρ q ∈ Ioo (e-ρ^2) e := by
      unfold clock
      constructor <;> nlinarith [mul_pos (sq_pos_of_pos hρ) hq.1,
        mul_neg_of_pos_of_neg (sq_pos_of_pos hρ) (sub_neg.mpr hq.2)]
    have hd : ρ*y ∈ Ioo 0 (2*δ) := by
      refine ⟨mul_pos hρ hy.1,?_⟩
      have hh := hy.2
      rw [← mul_div_assoc] at hh
      rw [mul_comm]
      exact (lt_div_iff₀ hρ).mp hh
    obtain ⟨j,hj⟩ := h.pde _ ht x _ hd
    rw [clock_phase e q hρ] at hj
    exact ⟨j.scaled hρ,_,_,_,g.coeff hρ h₁ hB (hb q (Ioo_subset_Icc_self hq)) x hy,
      by rw [Jet.scaled_res,hj,mul_zero]⟩

/-- Final profile in the inner collar at the physical end time.
Only radii smaller than δ are relevant to the limit. -/
def stopProfile (u : ℝ → Field) (e : ℝ → ℝ) (δ ρ s d : ℝ) :=
  if ρ ∈ Ioo 0 δ ∧ d ∈ Ioc 0 δ then u ρ (e ρ) s d else 0

theorem Profiles.physical_pairing {μ : Measure ℝ} [IsFiniteMeasure μ]
    (p : Profiles b a r L) {g : Geometry r δ B} (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hB : 0 ≤ B) (ha : ∀ s, |a s| ≤ B) (hb : ∀ t ∈ Icc (0:ℝ) 1, |b t| ≤ B)
    {ξ : ℝ → ℝ → ℝ} {n : ℝ → ℝ} {M : ℝ} (hx : WallTest ξ n M)
    (w : ℝ → Field) (endTime : ℝ → ℝ)
    (hw : ∀ ρ ∈ Ioo 0 δ, PassiveSlot g (w ρ) b a L (endTime ρ) ρ) :
    Tendsto (fun ρ =>
      (∫ s, ∫ d in Ioi (0:ℝ), stopProfile w endTime δ ρ s d * ξ s d ∂volume ∂μ) / ρ)
      (𝓝[>] 0) (𝓝 (-(∫ s, a s * p.shape.M (r s) * n s ∂μ))) := by
  let v := fun ρ => scaled (w ρ) (endTime ρ) ρ
  have h : ∀ ρ ∈ Ioo 0 δ, Packet (v ρ) b a r (2*(δ/ρ)) L (B+B^2) ρ :=
    fun ρ hρ => (hw ρ hρ).packet hρ.1 (hρ.2.le.trans hδ') hB ha hb
  have he : amplitude δ v = stopProfile w endTime δ := by
    funext ρ s d
    by_cases hρ : ρ ∈ Ioo 0 δ
    · simp [amplitude,stopProfile,v,scaled,clock,hρ.1.ne',mul_div_cancel₀ d hρ.1.ne']
    · simp [amplitude,stopProfile,hρ]
  rw [← he]
  exact p.pairing hδ (by positivity : 0 ≤ B+B^2) hx v h

end SingleControl.Pulse.Cylinder
