module
public import SingleControl.FreeEvolutionUnit

/-! # Simultaneous continuity in the energy path space -/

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

open TorusEvolution (sample extend extend_isometry sample_tendsto sample_ae extend_ae scaled_time)

theorem clock (T : ℝ) {v : P → ℝ} (hv : Continuous v) (hp : ∀ p, 0 < v p)
    (hm : ∀ p, MapsTo (fun t => v p * t) (Icc 0 T) (Icc 0 R))
    {w : P → TorusEvolution.Path E 0 R} (hw : Continuous w) :
    ∃ W : C(P,TorusEvolution.Path E 0 T), ∀ p,
      ⇑(W p) =ᵐ[volume.restrict (Icc 0 T)] fun t => v p • w p (v p*t) := by
  let W := fun p => sample 0 T 0 (v p) (hp p) (extend (w p))
  have hc : Continuous W := by
    apply continuous_iff_continuousAt.mpr
    intro p
    exact sample_tendsto 0 T tendsto_const_nhds (hv.tendsto p) (hp p) hp
      ((extend_isometry.continuous.comp hw).tendsto p)
  refine ⟨⟨fun p => v p • W p,hv.smul hc⟩,fun p => ?_⟩
  have he : Measure.QuasiMeasurePreserving (fun t => v p*t) volume volume :=
    Measure.quasiMeasurePreserving_smul volume (hp p).ne'
  filter_upwards [Lp.coeFn_smul (v p) (W p),sample_ae 0 T 0 (hp p) (extend (w p)),
    ae_restrict_mem measurableSet_Icc,ae_restrict_of_ae (he.ae (extend_ae (w p)))]
    with t h₁ h₂ ht h₃
  change (v p • W p : TorusEvolution.Path E 0 T) t = _
  rw [h₁,Pi.smul_apply]
  unfold W
  rw [h₂,zero_add,h₃,indicator_of_mem (hm p ht)]


theorem clock_agrees {w : Velocities Ω R} {z : Velocities Ω T} {u : ℝ → X Ω}
    (hν : 0 < ν) (hR : ν*T ≤ R)
    (hw : ⇑w =ᵐ[volume.restrict (Icc 0 R)] u)
    (hz : ⇑z =ᵐ[τ] fun t => ν • w (ν*t)) :
    ⇑z =ᵐ[τ] fun t => ν • u (ν*t) := by
  have hc : Measure.QuasiMeasurePreserving (fun t => ν*t) τ (volume.restrict (Icc 0 R)) :=
    (Measure.quasiMeasurePreserving_smul volume hν.ne').restrict (scaled_time hν hR)
  filter_upwards [hc.ae hw,hz] with t ht h
  rw [h,ht]

omit [TopologicalSpace P] in
theorem energy_read (dom : Domain Ω Γ)
    {v : P → ℝ} {x : P → Energy Ω} {f : P → Drive Ω T}
    {A : P → Inputs Ω (Energy Ω) R} {p : P} {hR : 0 ≤ R}
    {U : C(Inputs Ω (Energy Ω) R,History (Energy Ω) R)}
    {w : Velocities Ω R} {z : Velocities Ω T}
    (hp : 0 < v p) (hT : 0 < T) (hd : v p*T ≤ R)
    (hA : A p = ((v p)⁻¹ • x p,normalize R 0 hp (f p)))
    (q : EnergyVelocity Ω 1 R (A p).1.val (A p).2)
    (hq : ∀ t : Icc (0:ℝ) R, (U (A p) t).val = q.U t)
    (hw : ⇑w =ᵐ[volume.restrict (Icc 0 R)] q.w)
    (hz : ⇑z =ᵐ[τ] fun t => v p • w (v p*t))
    (hF : ⇑(f p) =ᵐ[τ] F) :
    ∃ a : EnergyVelocity Ω (v p) T (x p).val F,
      RegularAfter a ∧ (∀ t : Icc (0:ℝ) T, (index R hR U A v (t,p)).val = a.U t) ∧
        ⇑z =ᵐ[τ] a.w := by
  have hx' : v p • (A p).1.val = (x p).val := by
    rw [hA]
    exact smul_inv_smul₀ hp.ne' (x p).val
  have hr : (fun t => v p ^ 2 • (A p).2 (v p*t)) =ᵐ[τ] F := by
    rw [hA]
    simpa only [zero_add] using restore hp le_rfl (le_of_eq (zero_add T)) hd (f p) hF
  obtain ⟨a,ha,hw'⟩ := scaled_solution hp hT.le hd q hx' hr
  refine ⟨a,regular_after dom hp ((Lp.memLp (f p)).ae_eq hF) a,?_,?_⟩
  · intro t
    rw [ha]
    exact index_value (ι := (Solenoidal Ω).subtypeL) hR U A v p (q := q)
      hq (scaled_time hp hd t.property)
  · rw [hw']
    exact clock_agrees hp hd hw hz

theorem energy_clock (T : ℝ) {v : P → ℝ} (hv : Continuous v) (hp : ∀ p, 0 < v p)
    (hm : ∀ p, MapsTo (fun t => v p * t) (Icc 0 T) (Icc 0 R))
    {w : P → Velocities Ω R} (hw : Continuous w) :
    ∃ W : C(P,Velocities Ω T), ∀ p,
      ⇑(W p) =ᵐ[volume.restrict (Icc 0 T)] fun t => v p • w p (v p*t) :=
  clock (E := X Ω) (w := w) T hv hp hm hw

theorem velocity_clock (T : ℝ) {v : P → ℝ} (hv : Continuous v)
    (hR : 0 ≤ R) (U : C(Inputs Ω (Energy Ω) R,History (Energy Ω) R))
    {A : P → Inputs Ω (Energy Ω) R} (hA : Continuous A) :
    ∃ V : C(P,History (Energy Ω) T), ∀ p, ∀ t : Icc (0:ℝ) T,
      V p t = index R hR U A v (t,p) := by
  let V : C(P × Icc (0:ℝ) T,Energy Ω) :=
    ⟨fun z => index _ hR U A v (z.2,z.1),
      (index_continuous hR U hA hv).comp
      ((continuous_subtype_val.comp continuous_snd).prodMk continuous_fst)⟩
  exact ⟨V.curry, fun _ _ => rfl⟩


theorem normalized_clocks {v : P → ℝ} {A : P → Inputs Ω (Energy Ω) R}
    (hv : Continuous v) (hpos : ∀ p, 0 < v p) (hd : ∀ p, v p*T ≤ R)
    (hA : Continuous A) (W : C(Inputs Ω (Energy Ω) R,Velocities Ω R)) :
    ∃ Z : C(P,Velocities Ω T), ∀ p,
      ⇑(Z p) =ᵐ[τ] fun t => v p • W (A p) (v p*t) := by
  have hm (p : P) := scaled_time (hpos p) (hd p)
  exact energy_clock (Ω := Ω) (R := R) (w := fun p => W (A p)) T hv hpos hm
    (W.continuous.comp hA)

theorem normalized_family (dom : Domain Ω Γ) (hT : 0 < T) (hR : 0 < R)
    {v : P → ℝ} {x : P → Energy Ω} {f : P → Drive Ω T} {A : P → Inputs Ω (Energy Ω) R}
    (hv : Continuous v) (hpos : ∀ p, 0 < v p) (hd : ∀ p, v p*T ≤ R)
    (hA : Continuous A) (hA' : ∀ p, A p = ((v p)⁻¹ • x p,normalize R 0 (hpos p) (f p))) :
    ∃ U : C(P,History (Energy Ω) T), ∃ W : C(P,Velocities Ω T),
      ∀ p, ∀ F : ℝ → H Ω, ⇑(f p) =ᵐ[τ] F →
      ∃ a : EnergyVelocity Ω (v p) T (x p).val F,
        RegularAfter a ∧ (∀ t : Icc (0:ℝ) T, (U p t).val = a.U t) ∧ ⇑(W p) =ᵐ[τ] a.w := by
  refine (energy_paths dom one_pos hR).elim fun U hU => hU.elim fun W h =>
    (normalized_clocks hv hpos hd hA W).elim fun Z hZ =>
      (velocity_clock T hv hR.le U hA).elim fun V hV => ⟨V,Z,?_⟩
  intro p F hF
  refine (h (A p)).elim fun q hq => ?_
  refine (energy_read (x := x) (f := f) (A := A) (p := p) (U := U) (hR := hR.le)
    (v := v) (w := W (A p)) (z := Z p) dom (hpos p) hT (hd p) (hA' p) q hq.1 hq.2
    (hZ p) hF).imp fun a ha => ⟨ha.1,?_,ha.2.2⟩
  intro t
  rw [hV p t]
  exact ha.2.1 t

theorem energy_family (dom : Domain Ω Γ) (hT : 0 < T) (hl : 0 < l) (hL : l ≤ L)
    {v : P → ℝ} {x : P → Energy Ω} {f : P → Drive Ω T}
    (hv : Continuous v) (hp : ∀ p, v p ∈ Icc l L) (hx : Continuous x) (hf : Continuous f) :
    ∃ U : C(P,History (Energy Ω) T), ∃ W : C(P,Velocities Ω T),
      ∀ p, ∀ F : ℝ → H Ω, ⇑(f p) =ᵐ[τ] F →
      ∃ a : EnergyVelocity Ω (v p) T (x p).val F,
        RegularAfter a ∧ (∀ t : Icc (0:ℝ) T, (U p t).val = a.U t) ∧ ⇑(W p) =ᵐ[τ] a.w := by
  have hR := mul_pos (hl.trans_le hL) hT
  have hpos (p : P) := hl.trans_le (hp p).1
  have hd (p : P) := mul_le_mul_of_nonneg_right (hp p).2 hT.le
  let A : P → Inputs Ω (Energy Ω) (L*T) := fun p =>
    ((v p)⁻¹ • x p,normalize (L*T) 0 (hpos p) (f p))
  have hA : Continuous A :=
    ((hv.inv₀ (fun p => (hpos p).ne')).smul hx).prodMk
      (normalize_continuous _ hv hpos continuous_const hf)
  exact normalized_family (v := v) (x := x) (f := f) dom hT hR hv hpos hd hA (fun _ => rfl)

end SingleControl.FreeEvolution
