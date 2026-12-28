module
public import SingleControl.FreeEvolutionDelay
import Mathlib.Tactic.Linarith

/-! # Delayed smoothing with simultaneous dependence on all the data -/

@[expose] public noncomputable section
namespace SingleControl.FreeEvolution
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace
open Planar.FreeControl
open SingleControl.Reset (Drive)
variable {Ω Γ : Set Plane} {ν T R d s t b l L K : ℝ}
  {x y : H Ω} {F G : ℝ → H Ω}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)

/-- The same closed interval of positive delays works on the whole
viscosity interval. The length of the original interval can be arbitrary. -/
theorem smoothing (dom : Domain Ω Γ) (hb : b ∈ Ioc (0:ℝ) T) (hl : 0 < l) (hL : l ≤ L) :
    ∃ U : C(ℝ × ℝ × Parameters Ω (Energy Ω) l L T,X Ω),
      ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T →
      ∀ p : Parameters Ω (Energy Ω) l L T, ∀ F : ℝ → H Ω, ⇑p.2.2 =ᵐ[τ] F →
      ∃ a : EnergyVelocity Ω p.2.1.val (t-s) p.1.val (fun r => F (s+r)),
        ∀ r ∈ Icc b (t-s), val Ω (U (s,s+r,p)) = a.U r := by
  let P := ℝ × ℝ × Parameters Ω (Energy Ω) l L T
  let v : P → ℝ := fun p => p.2.2.2.1.val
  have hv : Continuous v := continuous_subtype_val.comp continuous_snd.snd.snd.fst
  have hp (p : P) : 0 < v p := hl.trans_le p.2.2.2.1.property.1
  let A : P → Inputs Ω (Energy Ω) (L*T) := fun z =>
    ((v z)⁻¹ • z.2.2.1,normalize (L*T) z.1 (hp z) z.2.2.2.2)
  have hA : Continuous A :=
    ((hv.inv₀ (fun z => (hp z).ne')).smul continuous_snd.snd.fst).prodMk
      (normalize_continuous _ hv hp continuous_fst continuous_snd.snd.snd.snd)
  have hR : l*b ∈ Ioc (0:ℝ) (L*T) :=
    ⟨mul_pos hl hb.1,mul_le_mul hL hb.2 hb.1.le (hl.le.trans hL)⟩
  obtain ⟨V,hV⟩ := unit_delay dom hR
  let U (z : P) := v z • V (v z*(z.2.1-z.1),A z)
  have hU : Continuous U := hv.smul (V.continuous.comp
    ((hv.mul (continuous_snd.fst.sub continuous_fst)).prodMk hA))
  refine ⟨⟨U,hU⟩,?_⟩
  intro s t hs hst ht p F hF
  let ν := p.2.1.val
  have hν : 0 < ν := hp (s,t,p)
  have hd : ν*(t-s) ≤ L*T :=
    mul_le_mul p.2.1.property.2 ((sub_le_self _ hs).trans ht)
      (sub_nonneg.mpr hst) (hl.le.trans hL)
  let z : P := (s,t,p)
  obtain ⟨q⟩ := dom.exists_energy_velocity (hR.1.trans_le hR.2) one_pos _
    (A z).1.property _ (Lp.memLp (A z).2)
  have hx : ν • (A z).1.val = p.1.val := smul_inv_smul₀ hν.ne' p.1.val
  obtain ⟨a,ha,_⟩ := scaled_solution hν (sub_nonneg.mpr hst) hd q hx
    (restore hν hs (by linarith) hd p.2.2 hF)
  refine ⟨a,?_⟩
  intro r hr
  have hr' : ν*r ∈ Icc (l*b) (L*T) :=
    ⟨mul_le_mul p.2.1.property.1 hr.1 hb.1.le hν.le,
      (mul_le_mul_of_nonneg_left hr.2 hν.le).trans hd⟩
  change val Ω (ν • V (ν*(s+r-s),A z)) = _
  rw [map_smul,add_sub_cancel_left,hV (A z) q _ hr',ha]

end SingleControl.FreeEvolution
