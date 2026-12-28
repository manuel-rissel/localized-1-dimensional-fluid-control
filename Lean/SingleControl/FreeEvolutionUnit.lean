module
public import SingleControl.FreeEvolutionScale
public import SingleControl.FreeEvolutionStrong
import Mathlib.Tactic.Linarith

/-! # Parametric solution maps and their unit-viscosity representatives -/

@[expose] public noncomputable section
namespace SingleControl.FreeEvolution
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace
open Planar.FreeControl
open SingleControl.Reset (Drive)
variable {Ω Γ : Set Plane} {ν T R d s t b l L K : ℝ}
  {x y : H Ω} {F G : ℝ → H Ω}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {P : Type} [TopologicalSpace P] {ι : E →L[ℝ] H Ω}

/-- A common formulation for the two spaces H and V. The maps may live
in different topologies and are read through the corresponding inclusion. -/
def UnitMap (ι : E →L[ℝ] H Ω) (R : ℝ) : Prop :=
  ∃ U : C(Inputs Ω E R,History E R),
    ∀ p : Inputs Ω E R, ∃ a : EnergyVelocity Ω 1 R (ι p.1) p.2,
      ∀ t : Icc (0:ℝ) R, ι (U p t) = a.U t

theorem unit_energy (dom : Domain Ω Γ) (hR : 0 < R) :
    UnitMap (Solenoidal Ω).subtypeL R := by
  obtain ⟨U,_,h⟩ := energy_paths dom one_pos hR
  refine ⟨U,fun p => ?_⟩
  obtain ⟨a,he,_⟩ := h p
  exact ⟨a,he⟩

theorem unit_strong (dom : Domain Ω Γ) (hR : 0 < R) :
    UnitMap (val Ω) R := by
  obtain ⟨U,h⟩ := strong_family (P := Inputs Ω (X Ω) R) dom hR (continuous_const (y := 1))
    (fun _ => one_pos) continuous_fst continuous_snd
  refine ⟨U,fun p => ?_⟩
  obtain ⟨a,_,he⟩ := h p
  exact ⟨a,he⟩

def index (R : ℝ) (hR : 0 ≤ R)
    (U : C(Inputs Ω E R,History E R))
    (A : P → Inputs Ω E R) (v : P → ℝ) (z : ℝ × P) : E :=
  v z.2 • U (A z.2) (projIcc 0 R hR (v z.2*z.1))

theorem index_continuous (hR : 0 ≤ R) (U : C(Inputs Ω E R,History E R))
    {A : P → Inputs Ω E R} {v : P → ℝ} (hA : Continuous A) (hv : Continuous v) :
    Continuous (index R hR U A v) := by
  have h := hv.comp (continuous_snd (X := ℝ))
  exact h.smul ((U.continuous.comp (hA.comp continuous_snd)).eval
    (continuous_projIcc.comp (h.mul continuous_fst)))

omit [TopologicalSpace P] in
theorem index_value (hR : 0 ≤ R) (U : C(Inputs Ω E R,History E R))
    (A : P → Inputs Ω E R) (v : P → ℝ) (p : P) {q : EnergyVelocity Ω 1 R
      (ι (A p).1) (A p).2} (he : ∀ t : Icc (0:ℝ) R, ι (U (A p) t) = q.U t)
    (ht : v p*t ∈ Icc 0 R) : ι (index R hR U A v (t,p)) = v p • q.U (v p*t) := by
  unfold index
  dsimp only
  rw [map_smul,he,projIcc_of_mem hR ht]

/-- Continuous dependence in the full time-parameter product. The
solution is specified for each physical force representative. -/
theorem UnitMap.family (h : UnitMap ι (L*T)) {v s₀ : P → ℝ} {x : P → E} {f : P → Drive Ω T}
    (hT : 0 < T) (hl : 0 < l) (hL : l ≤ L)
    (hv : Continuous v) (hp : ∀ p, v p ∈ Icc l L)
    (hs : Continuous s₀) (h₀ : ∀ p, 0 ≤ s₀ p) (hx : Continuous x) (hf : Continuous f) :
    ∃ U : C(ℝ × P,E), ∀ p, ∀ d : ℝ, 0 ≤ d → s₀ p+d ≤ T →
      ∀ F : ℝ → H Ω, ⇑(f p) =ᵐ[τ] F →
      ∃ a : EnergyVelocity Ω (v p) d (ι (x p)) (fun r => F (s₀ p+r)),
        ∀ t ∈ Icc 0 d, ι (U (t,p)) = a.U t := by
  obtain ⟨U,hU⟩ := h
  have hpos (p : P) := hl.trans_le (hp p).1
  let A : P → Inputs Ω E (L*T) := fun p =>
    ((v p)⁻¹ • x p,normalize (L*T) (s₀ p) (hpos p) (f p))
  have hA : Continuous A :=
    ((hv.inv₀ (fun p => (hpos p).ne')).smul hx).prodMk
      (normalize_continuous _ hv hpos hs hf)
  have hR := (mul_pos (hl.trans_le hL) hT).le
  refine ⟨⟨index _ hR U A v,index_continuous hR U hA hv⟩,?_⟩
  intro p d hd he F hF
  have hd' : v p*d ≤ L*T := mul_le_mul (hp p).2 (by linarith [h₀ p]) hd (hl.le.trans hL)
  obtain ⟨q,hq⟩ := hU (A p)
  have hvx : v p • ι (A p).1 = ι (x p) := by
    change v p • ι ((v p)⁻¹ • x p) = _
    rw [map_smul,smul_inv_smul₀ (hpos p).ne']
  obtain ⟨a,ha,_⟩ := scaled_solution (hpos p) hd hd' q hvx
    (restore (hpos p) (h₀ p) he hd' (f p) hF)
  refine ⟨a,?_⟩
  intro t ht
  rw [ha]
  exact index_value hR U A v p (q := q) hq (TorusEvolution.scaled_time (hpos p) hd' ht)

end SingleControl.FreeEvolution
