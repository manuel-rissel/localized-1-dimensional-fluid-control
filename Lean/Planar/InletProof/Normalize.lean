module

public import Planar.InletProof.ArcIntegral
public import Planar.InletProof.Extend

/-! # Normalizing both fluxes by a change of the two scalar controls -/

@[expose] public noncomputable section
namespace Planar.InletProof
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane}
set_option maxHeartbeats 1500000

open ArcControl

variable {c : Arcs Ω Γ} (p : Densities c) (q : ℝ → ℝ) (k : ℝ)

def flux := Wall.q₀ p.u p.v
def ratioAt (z : ℝ) := 3/2 + k * (q z / flux p z)
def mixed := (3/2:ℝ) • flux p + k • q

theorem flux_on : OnArcs c (flux p) :=
  ⟨p.smooth_v.sub p.smooth_u, fun z hz => by
    simp [flux,Wall.q₀,p.in_off z (fun h => hz (Or.inl h)),p.out_off z (fun h => hz (Or.inr h))]⟩

theorem flux_in {t : ℝ} (ht : t ∈ Ioo 0 c.L) : flux p t = -p.u t := by
  have h : t ∉ Ioo c.d c.e := fun h' => by linarith [ht.2,h'.1,c.gap]
  simp [flux,Wall.q₀,p.out_off t h]

theorem flux_out {t : ℝ} (ht : t ∈ Ioo c.d c.e) : flux p t = p.v t := by
  have h : t ∉ Ioo 0 c.L := fun h' => by linarith [ht.1,h'.2,c.gap]
  simp [flux,Wall.q₀,p.in_off t h]

theorem flux_ne {t : ℝ} (ht : t ∈ ArcControl.region c) : flux p t ≠ 0 := by
  rcases ht with ht|ht
  · rw [flux_in p ht]
    exact neg_ne_zero.mpr (p.in_pos _ ht).ne'
  · rw [flux_out p ht]
    exact (p.out_pos _ ht).ne'

theorem flux_integral : (∫ t, flux p t) = 0 := by
  unfold flux Wall.q₀
  rw [integral_sub (p.smooth_v.continuous.integrable_of_hasCompactSupport p.compact_v)
    (p.smooth_u.continuous.integrable_of_hasCompactSupport p.compact_u),p.mass_u,p.mass_v,sub_self]

theorem mixed_eq {t : ℝ} (ht : t ∈ ArcControl.region c) :
    mixed p q k t = ratioAt p q k t * flux p t := by
  simp only [mixed,Pi.add_apply,Pi.smul_apply,smul_eq_mul,ratioAt]
  rw [add_mul,mul_assoc k,div_mul_cancel₀ _ (flux_ne p ht)]

structure Normalization where
  scale : ℝ
  pos : 0 < scale
  range : MapsTo (ratioAt p q scale) (ArcControl.region c) (Ioo 1 2)
  coord : ℝ → ℝ
  continuous : Continuous coord
  agree : EqOn coord (ratioAt p q scale ∘ c.inletPos) (Ioo 1 2)
  injective : InjOn coord (Ioo 1 2)

variable {p q} {φ : ℝ → ℝ}

theorem choose_scale (h : Saturates p q φ) :
    ∃ k : ℝ, 0 < k ∧ MapsTo (ratioAt p q k) (ArcControl.region c) (Ioo 1 2) := by
  obtain ⟨_,_,_,_,_,⟨C,hC⟩,_⟩ := h
  let k := 1 / (4*(|C|+1))
  have hk : 0 < k := by unfold k; positivity
  have hm : k * (|C|+1) = 1/4 := by
    have : 0 < |C| + 1 := by positivity
    unfold k
    field_simp
  refine ⟨k,hk,?_⟩
  intro z hz
  have hb : |k * (q z / flux p z)| ≤ 1/4 := by
    rw [abs_mul,abs_of_pos hk,← hm]
    exact mul_le_mul_of_nonneg_left ((hC z hz).trans ((le_abs_self C).trans
      (le_add_of_nonneg_right zero_le_one))) hk.le
  unfold ratioAt
  constructor <;> linarith [abs_le.mp hb |>.1,abs_le.mp hb |>.2]

theorem normalize (h : Saturates p q φ) : Nonempty (Normalization p q) := by
  obtain ⟨k,hk,hr⟩ := choose_scale h
  let f := ratioAt p q k ∘ c.inletPos
  have hI : MapsTo c.inletPos (Ioo (1:ℝ) 2) (ArcControl.region c) :=
    fun _ hy => Or.inl (c.inlet_iff.mpr hy)
  have hC : ContinuousOn f (Ioo 1 2) :=
    (continuousOn_const.add (continuousOn_const.mul
      (h.1.continuous.continuousOn.div (flux_on p).1.continuous.continuousOn
        (fun _ hx => flux_ne p hx)))).comp c.inlet_smooth.continuous.continuousOn hI
  have hm : StrictMono c.inletPos := fun x y hxy =>
    mul_lt_mul_of_pos_left (sub_lt_sub_right hxy _) c.pos
  have hM : StrictMonoOn f (Ioo 1 2) ∨ StrictAntiOn f (Ioo 1 2) := by
    rcases h.2.2.2.2.2.2.1 with hi|hi
    · exact Or.inl (fun _ hx _ hy hxy => add_lt_add_right
        (mul_lt_mul_of_pos_left (hi (c.inlet_iff.mpr hx) (c.inlet_iff.mpr hy) (hm hxy)) hk) _)
    · exact Or.inr (fun _ hx _ hy hxy => add_lt_add_right
        (mul_lt_mul_of_pos_left (hi (c.inlet_iff.mpr hx) (c.inlet_iff.mpr hy) (hm hxy)) hk) _)
  obtain ⟨r,hc,he⟩ := extend_label hC
    (hM.imp StrictMonoOn.monotoneOn StrictAntiOn.antitoneOn) (hr.comp hI)
  refine ⟨k,hk,hr,r,hc,he,?_⟩
  intro x hx y hy hxy
  have h' : f x = f y := (he hx).symm.trans (hxy.trans (he hy))
  exact hM.elim (fun hl => hl.injOn hx hy h') (fun hl => hl.injOn hx hy h')

end Planar.InletProof
