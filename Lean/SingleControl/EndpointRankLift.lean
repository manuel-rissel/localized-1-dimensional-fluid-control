module
public import SingleControl.EndpointRankVariation
public import SingleControl.Evolution

/-! # Polynomial drift and flux of the velocity lift -/

@[expose] public noncomputable section
namespace SingleControl.EndpointRank
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology ContDiff

variable {Ω Γ : Set Plane} {a T ν : ℝ} {A B : Background Ω}

/-- Convert the prescribed amplitude to the normalization of the lifted pair. -/
def amplitude (a T : ℝ) : Coeff a T true →L[ℝ] C(Icc (0:ℝ) (T-a),ℝ) :=
  (2/3:ℝ) • signal a T true

def rate (a T : ℝ) : Coeff a T true →L[ℝ] C(Icc (0:ℝ) (T-a),ℝ) :=
  (2/3:ℝ) • slope a T true

theorem amplitude_analytic (u : Coeff a T true) : AnalyticAt ℝ (amplitude a T) u :=
  (signal_analytic u).const_smul (c := (2/3:ℝ))

theorem rate_analytic (u : Coeff a T true) : AnalyticAt ℝ (rate a T) u :=
  (slope_analytic u).const_smul (c := (2/3:ℝ))

theorem amplitude_at (u : space a T true) {t : ℝ} (ht : t ∈ Icc (0:ℝ) (T-a)) :
    amplitude a T (weaken a T true u) ⟨t,ht⟩ = Wall.scale u.val (a+t) := rfl

theorem rate_at (u : space a T true) {t : ℝ} (ht : t ∈ Icc (0:ℝ) (T-a)) :
    rate a T (weaken a T true u) ⟨t,ht⟩ = deriv (Wall.scale u.val) (a+t) := by
  change 2/3 * slope a T true (weaken a T true u) ⟨t,ht⟩ = _
  rw [slope_at]
  exact (((u.val.contDiff.differentiable (by simp) (a+t)).hasDerivAt.const_mul (2/3:ℝ))).deriv.symm

/-- The mixed terms are linear in the homogeneous vorticity. -/
def mixedOperator (dom : Domain Ω Γ) (n : Action B) : Scalar Ω →L[ℝ] H Ω :=
  (turnField Ω).comp ((n.M + n.N).comp
    ((X Ω).subtypeL.comp (reconstruction dom.curl_bijective).toContinuousLinearMap))

theorem mixedOperator_at (dom : Domain Ω Γ) (n : Action B) (z : Scalar Ω) :
    mixedOperator dom n z = turnField Ω ((n.M + n.N) (dom.tangent z).val) := rfl

def wallDrift (dom : Domain Ω Γ) (ht : 0 < T-a) (n : Action B) :
    Coeff a T true →L[ℝ] Drift Ω (T-a) :=
  (multiple ht (mixedOperator dom n)).comp (amplitude a T)

/-- The remaining terms are quadratic, linear or constant in the coefficient. -/
def wallForce (ht : 0 < T-a) (ν : ℝ) (n : Action B) (G : Flux Ω (T-a))
    (u : Coeff a T true) : Flux Ω (T-a) :=
  let b := amplitude a T u
  rotate Ω (T-a) (G + (multiple ht (n.M B.j.val) (b*b) -
    multiple ht (ν • n.L) b - multiple ht (B.j.val 0) (rate a T u)))

theorem wallDrift_analytic (dom : Domain Ω Γ) (ht : 0 < T-a) (n : Action B) :
    AnalyticOnNhd ℝ (wallDrift dom ht n) univ :=
  fun u _ => ((multiple ht (mixedOperator dom n)).analyticAt _).comp (amplitude_analytic u)

theorem wallForce_analytic (ht : 0 < T-a) (ν : ℝ) (n : Action B) (G : Flux Ω (T-a)) :
    AnalyticOnNhd ℝ (wallForce ht ν n G) univ := by
  intro u _
  have hb := amplitude_analytic u
  have hh := ((multiple ht (n.M B.j.val)).analyticAt _).comp (hb.mul hb)
  have hl := ((multiple ht (ν • n.L)).analyticAt _).comp hb
  have hd := ((multiple ht (B.j.val 0)).analyticAt _).comp (rate_analytic u)
  exact ((rotate Ω (T-a)).analyticAt _).comp
    (analyticAt_const.add ((hh.sub hl).sub hd))

theorem offset_zero (m : Action A) (n : Action B) (ν b db : ℝ) :
    m.offset n ν 0 b 0 db = (b*b) • n.M B.j.val - b • (ν • n.L) - db • B.j.val 0 := by
  change (0:ℝ) • m.M ((0:ℝ) • A.j.val + b • B.j.val) +
    b • n.M ((0:ℝ) • A.j.val + b • B.j.val) -
    ν • ((0:ℝ) • m.L + b • n.L) - ((0:ℝ) • A.j.val 0 + db • B.j.val 0) = _
  simp only [zero_smul,zero_add,map_smul,smul_smul,mul_comm ν b,zero_mul]

theorem mixed_zero (dom : Domain Ω Γ) (m : Action A) (n : Action B) (b : ℝ) (z : Scalar Ω) :
    turnField Ω (m.mixed n 0 b (dom.tangent z).val) = (b • mixedOperator dom n) z := by
  change turnField Ω ((0:ℝ) • (m.M + m.N) (dom.tangent z).val +
    b • (n.M + n.N) (dom.tangent z).val) = b • mixedOperator dom n z
  rw [zero_smul,zero_add,map_smul,mixedOperator_at]

end SingleControl.EndpointRank
