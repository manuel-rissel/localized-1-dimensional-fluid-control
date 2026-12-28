module
public import SingleControl.EndpointRankCurl
public import SingleControl.EndpointRankControl

/-! # Time translation and analytic endpoint evaluation -/

@[expose] public noncomputable section
namespace SingleControl.EndpointRank
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology ContDiff

variable {Ω Γ : Set Plane} {ν a T : ℝ} {wall : Bool}
  {A E : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Recover the terminal value by the Dirichlet inverse of curl. -/
def velocity (dom : Domain Ω Γ) (hT : 0 < T) : State Ω T →L[ℝ] X Ω :=
  (reconstruction dom.curl_bijective).toContinuousLinearMap.comp
    ((ContinuousMap.evalCLM ℝ (⟨T,right_mem_Icc.mpr hT.le⟩ : Icc (0:ℝ) T)).comp
      (ContinuousLinearMap.fst ℝ _ _))

theorem velocity_at (dom : Domain Ω Γ) (hT : 0 < T) {u : X Ω} {f : ℝ → H Ω}
    {e : EnergyVelocity Ω ν T (val Ω u) f} (q : CurlPath e) :
    velocity dom hT (path q) = reconstruction dom.curl_bijective (q.z T) := rfl

theorem velocity_val (dom : Domain Ω Γ) (hT : 0 < T) {u : X Ω} {f : ℝ → H Ω}
    {e : EnergyVelocity Ω ν T (val Ω u) f} (q : CurlPath e) :
    val Ω (velocity dom hT (path q)) = e.U T := by
  have ht : T ∈ Icc (0:ℝ) T := right_mem_Icc.mpr hT.le
  obtain ⟨v,hv⟩ := q.strong T ht
  rw [velocity_at, ← q.value T ht v hv,reconstruction_curl]
  exact hv

def delay (a T : ℝ) : C(Icc (0:ℝ) (T-a),Icc a T) :=
  ⟨fun t => ⟨a + t.val,by
    obtain ⟨h,h'⟩ := t.property
    exact ⟨le_add_of_nonneg_right h,by linarith⟩⟩,by fun_prop⟩

def signal (a T : ℝ) (wall : Bool) :
    Coeff a T wall →L[ℝ] C(Icc (0:ℝ) (T-a),ℝ) :=
  (ContinuousMap.compCLM ℝ ℝ (delay a T)).comp
    ((ContinuousLinearMap.fst ℝ _ _).comp (jet a T wall).toLinearMap.range.subtypeL)

def slope (a T : ℝ) (wall : Bool) :
    Coeff a T wall →L[ℝ] C(Icc (0:ℝ) (T-a),ℝ) :=
  (ContinuousMap.compCLM ℝ ℝ (delay a T)).comp
    ((ContinuousLinearMap.snd ℝ _ _).comp (jet a T wall).toLinearMap.range.subtypeL)

theorem signal_at (u : space a T wall) {t : ℝ} (ht : t ∈ Icc (0:ℝ) (T-a)) :
    signal a T wall (weaken a T wall u) ⟨t,ht⟩ = u.val (a+t) := rfl

theorem slope_at (u : space a T wall) {t : ℝ} (ht : t ∈ Icc (0:ℝ) (T-a)) :
    slope a T wall (weaken a T wall u) ⟨t,ht⟩ = deriv u.val (a+t) :=
  jet_deriv u (delay a T ⟨t,ht⟩)

theorem signal_analytic (u : Coeff a T wall) : AnalyticAt ℝ (signal a T wall) u :=
  ContinuousLinearMap.analyticAt (𝕜 := ℝ) (E := Coeff a T wall) (F := C(Icc (0:ℝ) (T-a),ℝ))
    (signal a T wall) u

theorem slope_analytic (u : Coeff a T wall) : AnalyticAt ℝ (slope a T wall) u :=
  ContinuousLinearMap.analyticAt (𝕜 := ℝ) (E := Coeff a T wall) (F := C(Icc (0:ℝ) (T-a),ℝ))
    (slope a T wall) u

local notation "τ" => volume.restrict (Icc (0:ℝ) T)

/-- Sample a scalar control multiplying a constant vector. -/
def multiple (hT : 0 < T) (v : E) : C(Icc (0:ℝ) T,ℝ) →L[ℝ] Lp E 2 τ :=
  (((ContinuousLinearMap.id ℝ ℝ).smulRight v).compLpL 2 τ).comp (sample hT 2)

theorem multiple_ae (hT : 0 < T) (v : E) (z : C(Icc (0:ℝ) T,ℝ)) :
    ∀ᵐ t ∂τ, ∀ ht : t ∈ Icc (0:ℝ) T, multiple hT v z t = z ⟨t,ht⟩ • v := by
  let L := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  filter_upwards [L.coeFn_compLpL (sample hT 2 z),sample_ae hT 2 z] with t h hs ht
  exact h.trans (congrArg L (hs ht))

end SingleControl.EndpointRank
