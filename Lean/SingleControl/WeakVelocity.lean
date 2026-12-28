module
public import SingleControl.WeakVelocityTests

/-! # Equivalence and well-posedness of the distributional free equation -/
@[expose] public noncomputable section
namespace SingleControl.WeakVelocity
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane} {K ν T : ℝ} {x : H Ω} {F U : ℝ → H Ω} {w : ℝ → X Ω}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)

theorem from_energy (dom : Domain Ω Γ) (hf : MemLp F 2 τ)
    (a : EnergyVelocity Ω ν T x F) : Equation ν T x F a.U a.w := by
  refine ⟨a.continuous,a.initial,a.tangent,a.energy,a.agrees,?_⟩
  obtain ⟨K,⟨l⟩⟩ := dom.velocity_interpolation
  intro v χ hχ hs
  simp only [identity l]
  exact primitive_time_test (a := ⟪val Ω v,x⟫_ℝ)
    (evaluate (E := X Ω) (a.dual l hf) v) (fun t ht => a.equation l t ht v) χ hχ hs

def Equation.energyVelocity (a : Equation ν T x F U w) (hT : 0 < T) (hf : MemLp F 2 τ) :
    EnergyVelocity Ω ν T x F where
  U := U
  w := w
  initial := a.initial
  continuous := a.continuous
  tangent := a.tangent
  energy := a.energy
  agrees := a.agrees
  equation := by
    intro K l t ht v
    have hi := integrable (ν := ν) l hf a.continuous a.energy a.agrees v
    have he := time_increment hT ((continuousOn_const (c := val Ω v)).inner (𝕜 := ℝ) a.continuous) hi (fun χ hχ _ hs => by
        simpa only [identity l] using a.weak v χ hχ hs) t ht
    rw [a.initial] at he
    exact sub_eq_iff_eq_add'.mp he

theorem well_posed (dom : Domain Ω Γ) (hT : 0 < T) (hν : 0 < ν)
    (hx : x ∈ Solenoidal Ω) (hf : MemLp F 2 τ) :
    ∃ U w, Equation ν T x F U w ∧ ∀ V z, Equation ν T x F V z →
      EqOn U V (Icc 0 T) ∧ w =ᵐ[τ] z := by
  obtain ⟨a⟩ := dom.exists_energy_velocity hT hν x hx F hf
  exact ⟨a.U,a.w,from_energy dom hf a,
    fun _ _ h => a.unique (h.energyVelocity hT hf) dom hν hf⟩

end SingleControl.WeakVelocity

