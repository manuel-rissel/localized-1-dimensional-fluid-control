module
public import SingleControl.ImpulseGeneralTail
public import SingleControl.ImpulseGeneralTrace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # The limiting controls vanish on the final interval -/

@[expose] public noncomputable section
namespace SingleControl.ImpulseGeneral
open Set Real Filter Topology MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse SingleControl.Pulse.Cartesian SingleControl.Pulse.Cylinder
open scoped ContDiff InnerProductSpace
open SingleControl.Cone.Rough
open SingleControl.Calibration (Cut Grid derivative integrated signedSamples fresh shifted)
variable {A E Γ Ω : Set Plane} {B C D J K L N R T t γ δ β : ℝ} {f : Frame J}
  {κ : ℕ → Type} [∀ n, Fintype (κ n)] {m : ℕ}
  {p : ∀ n, κ n × Fin m → Slot} {h : ℕ → ℝ}
  {Y : Plane → Plane} {V₀ : H (interior A)} {dom : Domain (interior A) Γ}
  {l : VelocityInterpolation (interior A) K} {G : ℕ → Load (interior A) T}
  {P : ℕ → V (interior A) T →L[ℝ] Load (interior A) T}
  {q : ∀ n, Cut dom T T γ (h n) β C (p n) l (G n) (P n)}

open SingleControl.AppendixWall (Correction correction correction_ae WeakLoad)
open SingleControl.Calibration (Wall wallLoad wallLoad_test)
variable {Z : Correction J T} {Z' : ℕ → Correction J T}
   {c : ∀ n, Cells T (h n) (p n)} {d : ∀ n, κ n → Wall J}

variable {η : Type} [Fintype η] {M : Fields (interior A) η}
    {U : Scalar (interior A) →L[ℝ] H (interior A)}
    {w : ∀ n, η → κ n × Fin m → ℝ}
    {H₁ H₂ : ℕ → ℝ → Scalar (interior A) →L[ℝ] H (interior A)}
    {P' : ℕ → V (interior A) T →L[ℝ] Load (interior A) T}
variable {b W : ℝ} {F : Load (interior A) T}
    {x : H (interior A)} {v : V (interior A) T →L[ℝ] Load (interior A) T}
    {g : Lp (H (interior A)) 2 (time T)}
    {g' : ℕ → Lp (H (interior A)) 2 (time T)} {e : ℕ → Lp ℝ 2 (time T)}
variable {r : ∀ n, Raw dom Y V₀ T γ (h n) B (p n) l (G n) (P n)}
    {Z₀ : ℝ → H (interior A)}
variable {H₀ : ℝ → Scalar (interior A) →L[ℝ] H (interior A)}
    {tube : Tube f A E δ}


theorem Cells.effective_off {κ : Type} [Fintype κ] {h : ℝ} {p : κ × Fin m → Slot}
    (c : Cells T h p) (σ : κ × Fin m → ℝ → ℝ)
    (U : Scalar Ω →L[ℝ] H Ω) (M : Fields Ω η) (w : η → κ × Fin m → ℝ)
    (hs : ∀ i, (c.J i).stop ≤ b) (ht : b < t) : c.effective σ U M w t = 0 := by
  have he (u : κ × Fin m → ℝ) (N : Scalar Ω →L[ℝ] H Ω) : c.op u N t = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    exact indicator_of_notMem
      (fun hx : t ∈ c.interval i.1 => ht.not_ge (hx.2.trans (hs i.1))) _
  rw [effective,he,Finset.sum_eq_zero (fun i _ => he (w i) (M.op i)),add_zero]

theorem Sequence.approximate_off (a : Sequence f r η b x F Z Z₀ g)
    (hb : 0 ≤ b) (hs : ∀ n i, ((a.cell n).J i).stop ≤ b)
    (hp : ∀ n, Transported (P' n) (a.totalOp n)) (n : ℕ) (u : V (interior A) T) :
    ∀ᵐ t ∂volume.restrict (Icc b T), P' n u t = 0 := by
  have h : Icc b T ⊆ Icc 0 T := Icc_subset_Icc_left hb
  have hh : ∀ᵐ t ∂volume.restrict (Icc b T), t ∈ Ioc b T := by
    rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
    exact ae_restrict_mem measurableSet_Ioc
  filter_upwards [a.inactive hb n u,hh,ae_restrict_of_ae_restrict_of_subset h (hp n u),
    ae_restrict_of_ae_restrict_of_subset h ((r n).transport u)] with t ht hx he hf
  have hl : a.totalOp n t = (r n).N t := by
    rw [totalOp,(a.cell n).effective_off _ _ _ _ (hs n) hx.1,add_zero]
  refine Eq.trans ?_ ht
  refine ContinuousLinearMap.ext fun z => ?_
  refine (he z).trans (Eq.trans ?_ (hf z).symm)
  rw [hl]

theorem Sequence.final_transport (a : Sequence f r η b x F Z Z₀ g)
    (hb : 0 ≤ b) (hs : ∀ n i, ((a.cell n).J i).stop ≤ b)
    (hv : Transported v H₀) (hy : Multiplies T Z₀ H₀) (u : V (interior A) T) :
    ∀ᵐ t ∂volume.restrict (Icc b T), v u t = 0 :=
  drift_off_limit hb (a.operators hv hy).choose_spec.2 a.strong u
    (fun n => a.approximate_off hb hs (a.operators hv hy).choose_spec.1 n u)

theorem Sequence.final_source (a : Sequence f r η b x F Z Z₀ g)
    (tube : Tube f A E δ) (hb : 0 ≤ b) (hs : ∀ n i, ((a.cell n).J i).stop ≤ b) :
    ∀ᵐ t ∂volume.restrict (Icc b T), correction tube dom T Z t = 0 := by
  have hm : Icc b T ⊆ Icc 0 T := Icc_subset_Icc_left hb
  filter_upwards [a.trace_off hb hs,ae_restrict_of_ae_restrict_of_subset hm
    (correction_ae tube dom Z)] with t ht he
  refine ContinuousLinearMap.ext fun z => (he z).trans ?_
  rw [ht,map_zero]
  rfl

private theorem plus_zero {G H' : Load Ω T} {g : Lp (H Ω) 2 (time T)} (hb : 0 ≤ b)
    (ha : BodyOnly b G g) (he : ∀ᵐ t ∂volume.restrict (Icc b T), H' t = 0) :
    BodyOnly b (G + H') g := by
  have hm : Icc b T ⊆ Icc 0 T := Icc_subset_Icc_left hb
  filter_upwards [ha,he,ae_restrict_of_ae_restrict_of_subset hm (Lp.coeFn_add G H')] with t hf hz h
  exact h.trans ((congrArg (G t + ·) hz).trans ((add_zero _).trans hf))

theorem Sequence.final_body (a : Sequence f r η b x F Z Z₀ g)
    (tube : Tube f A E δ) (hb : 0 ≤ b) (hs : ∀ n i, ((a.cell n).J i).stop ≤ b)
    (hv : Transported v H₀) (hy : Multiplies T Z₀ H₀) (u : V (interior A) T) :
    BodyOnly b (F + correction tube dom T Z + v u) g :=
  plus_zero hb (plus_zero hb (body_limit hb a.load a.force a.free) (a.final_source tube hb hs))
    (a.final_transport hb hs hv hy u)

end SingleControl.ImpulseGeneral
