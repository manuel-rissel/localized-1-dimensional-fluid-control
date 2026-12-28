module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.TorusFourier

@[expose] public section

/-!
# Real fields inside the actual torus L² space

Complex Fourier series are a computational device for real fluid velocities.
Here complex conjugation is performed on actual measurable representatives,
its Fourier reflection law is proved using Bochner integrals, and the actual
torus Leray operator is proved to preserve real-valued functions.  In
particular, this property is not assumed of the coefficient multiplier.
-/

noncomputable section

namespace FlowAnalysis
namespace TorusReal

open MeasureTheory FourierLeray TorusFourier
open scoped ComplexConjugate ENNReal

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

def conjugateVector (v : Coefficient) : Coefficient :=
  WithLp.toLp 2 (fun i => conj (v i))

@[simp] theorem conjugateVector_apply (v : Coefficient) (i : Fin 2) :
    conjugateVector v i = conj (v i) := rfl

theorem squaredFrequency_neg (k : Frequency) : squaredFrequency (-k) = squaredFrequency k := by
  simp [squaredFrequency]

theorem divergence_neg_conjugate (k : Frequency) (v : Coefficient) :
    frequencyDivergence (-k) (conjugateVector v) = -conj (frequencyDivergence k v) := by
  simp [frequencyDivergence, Fin.sum_univ_two]

theorem multiplier_neg_conjugate (k : Frequency) (v : Coefficient) :
    multiplier (-k) (conjugateVector v) = conjugateVector (multiplier k v) := by
  ext i
  simp only [multiplier_coordinate_formula, conjugateVector_apply,
    divergence_neg_conjugate, squaredFrequency_neg, Pi.neg_apply, Int.cast_neg,
    map_sub, map_mul, map_div₀, map_intCast, Complex.conj_ofReal]
  ring

/-- Conjugation of the actual almost-everywhere component classes. -/
def conjugate (u : TorusL2) : TorusL2 := WithLp.toLp 2 (fun i => star (u i))

theorem conjugate_component_ae (u : TorusL2) (i : Fin 2) :
    (fun x : Torus => conjugate u i x) =ᵐ[volume] (fun x => conj (u i x)) :=
  Lp.coeFn_star (u i)

@[simp] theorem conjugate_involutive (u : TorusL2) : conjugate (conjugate u) = u := by
  ext1 i
  exact star_star (u i)

/-- Complex conjugation reverses the frequency; this is an integral identity. -/
theorem fourier_conjugate_component (u : TorusL2) (k : Frequency) (i : Fin 2) :
    fourier (conjugate u) k i = conj (fourier u (-k) i) := by
  rw [fourier_integral, fourier_integral, ← integral_conj]
  apply integral_congr_ae
  filter_upwards [conjugate_component_ae u i] with x hx
  simp [hx, UnitAddTorus.mFourier_neg]

theorem fourier_conjugate (u : TorusL2) (k : Frequency) :
    fourier (conjugate u) k = conjugateVector (fourier u (-k)) := by
  ext i
  exact fourier_conjugate_component u k i

/-- Real-valuedness refers to almost every point of the actual torus. -/
def IsReal (u : TorusL2) : Prop :=
  ∀ i : Fin 2, ∀ᵐ x : Torus ∂volume, conj (u i x) = u i x

theorem isReal_iff_conjugate (u : TorusL2) : IsReal u ↔ conjugate u = u := by
  constructor
  · intro h
    ext1 i
    apply Lp.ext
    filter_upwards [conjugate_component_ae u i, h i] with x hx hr
    exact hx.trans hr
  · intro h i
    have hi : conjugate u i = u i := congrArg (fun v : TorusL2 => v i) h
    filter_upwards [conjugate_component_ae u i] with x hx
    rw [hi] at hx
    exact hx.symm

theorem isReal_iff_fourier (u : TorusL2) :
    IsReal u ↔ ∀ k i, conj (fourier u (-k) i) = fourier u k i := by
  rw [isReal_iff_conjugate]
  constructor
  · intro h k i
    rw [← fourier_conjugate_component, h]
  · intro h
    apply fourier.injective
    ext k i
    exact (fourier_conjugate_component u k i).trans (h k i)

theorem leray_conjugate (u : TorusL2) : leray (conjugate u) = conjugate (leray u) := by
  apply fourier.injective
  ext k i
  have hv : fourier (leray (conjugate u)) k = fourier (conjugate (leray u)) k := by
    rw [leray_coefficient, fourier_conjugate, fourier_conjugate, leray_coefficient]
    simpa only [neg_neg] using multiplier_neg_conjugate (-k) (fourier u (-k))
  exact congrArg (fun v : Coefficient => v i) hv

/-- The complex Fourier construction really restricts to real fluid velocities. -/
theorem leray_preserves_real {u : TorusL2} (hu : IsReal u) : IsReal (leray u) := by
  apply (isReal_iff_conjugate _).mpr
  rw [← leray_conjugate, (isReal_iff_conjugate _).mp hu]

theorem ofContinuous_isReal (f : C(Torus, Coefficient))
    (hf : ∀ x i, conj (f x i) = f x i) : IsReal (ofContinuous f) := by
  intro i
  filter_upwards [ofContinuous_component_ae f i] with x hx
  simpa only [hx] using hf x i

/-- Hence the actual projected field has real values almost everywhere. -/
theorem leray_ofContinuous_isReal (f : C(Torus, Coefficient))
    (hf : ∀ x i, conj (f x i) = f x i) : IsReal (leray (ofContinuous f)) :=
  leray_preserves_real (ofContinuous_isReal f hf)

end TorusReal
end FlowAnalysis
