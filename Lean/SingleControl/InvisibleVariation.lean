module
public import SingleControl.EndpointRankBoundary

/-! # The first variation of the lifted evolution at rest -/

@[expose] public noncomputable section
namespace SingleControl.Invisible
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace

variable {Ω Γ : Set Plane} {ν T : ℝ}

open EndpointRank
variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  {dom : Domain Ω Γ}

theorem bilinear_zero {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : E →L[ℝ] F →L[ℝ] G) {u : A → E} {v : A → F}
    (hu : DifferentiableAt ℝ u 0) (hv : DifferentiableAt ℝ v 0) (hu0 : u 0 = 0) (hv0 : v 0 = 0) :
    HasFDerivAt (fun a => L (u a) (v a)) (0 : A →L[ℝ] G) 0 := by
  have h := (L.hasFDerivAt.comp (0 : A) hu.hasFDerivAt).clm_apply hv.hasFDerivAt
  simpa [Function.comp_def,hu0,hv0] using h

/-- Both factors vanish at rest, so the first variation satisfies a
linear heat equation with the actual derivative of the prescribed flux. -/
theorem heat_variation (p : Products dom) (hT : 0 < T) (hν : 0 < ν)
    (D : A →L[ℝ] Drift Ω T) {G : A → Flux Ω T} {J : A →L[ℝ] Flux Ω T}
    {s : A → State Ω T} (hg : G 0 = 0) (hd : HasFDerivAt G J 0)
    (hs : DifferentiableAt ℝ s 0) (he : ∀ u, Evolves p hT ν 0 (D u) (G u) (s u)) :
    s 0 = 0 ∧ ∀ u, Heat ν 0 (J u) (fderiv ℝ s 0 u) := by
  obtain ⟨S,hS⟩ := heat_solver dom hν hT
  choose F hf ha using he
  have hstate (u : A) : s u = S (F u) := (hf u).unique (hS _) hν
  have hzero : s 0 = 0 := by
    rw [hstate,zero_of_drift hν hT (hf 0) (sub_eq_zero.mp ((ha 0).trans hg)),map_zero]
  refine ⟨hzero,?_⟩
  let Q := fun u => act hT (D u + lift T p.M (s u).2) (s u).1
  have hq : HasFDerivAt Q (0 : A →L[ℝ] Flux Ω T) 0 := by
    refine bilinear_zero (act hT) (u := fun u => D u + lift T p.M (s u).2)
      (v := fun u => (s u).1) ?_ hs.fst ?_ ?_
    · exact D.differentiableAt.add ((lift T p.M).differentiableAt.comp (0 : A) hs.snd)
    · simp [hzero]
    · simp [hzero]
  have hF : F = G + Q := funext (fun u => sub_eq_iff_eq_add.mp (ha u))
  have hf' : HasFDerivAt F J 0 := by rw [hF]; simpa using hd.add hq
  have ht : s = S ∘ F := funext hstate
  have hd' : fderiv ℝ s 0 = S.comp J := by
    rw [ht]
    exact (S.hasFDerivAt.comp (0 : A) hf').fderiv
  rw [hd']
  exact fun u => hS (J u)

variable {a : ℝ} {B : Background Ω}

/-- The two linear terms of the normalized wall forcing. -/
def wallLinear (ht : 0 < T-a) (ν : ℝ) (n : Action B) :
    Coeff a T true →L[ℝ] Flux Ω (T-a) :=
  (rotate Ω (T-a)).comp
    (-(multiple ht (ν • n.L)).comp (amplitude a T) -
      (multiple ht (B.j.val 0)).comp (rate a T))

theorem wall_derivative (ht : 0 < T-a) (ν : ℝ) (n : Action B) :
    HasFDerivAt (wallForce ht ν n 0) (wallLinear ht ν n) 0 := by
  have hb := (amplitude a T).hasFDerivAt (x := 0)
  have hh := (multiple ht (n.M B.j.val)).hasFDerivAt.comp (0 : Coeff a T true) (hb.mul hb)
  have hl := (multiple ht (ν • n.L)).hasFDerivAt.comp (0 : Coeff a T true) hb
  have hd := (multiple ht (B.j.val 0)).hasFDerivAt.comp (0 : Coeff a T true) (rate a T).hasFDerivAt
  have hw := (rotate Ω (T-a)).hasFDerivAt.comp (0 : Coeff a T true) ((hh.sub hl).sub hd)
  unfold wallForce
  simpa [wallLinear,Function.comp_def,Pi.sub_def,Pi.mul_def] using hw

end SingleControl.Invisible
