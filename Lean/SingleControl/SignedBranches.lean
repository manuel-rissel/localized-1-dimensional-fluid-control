module

public import SingleControl.Translations
public import Mathlib.Basic.Real.Sign
import Mathlib.Topology.Connected.TotallyDisconnected

/-! # Equal-height branches for a signed inlet trace

The cut fixes the absolute speed. Its ratio on two branches can therefore
take only two values. Connectedness fixes one sign on the whole subband.
This determines the arclength identification and all probe components.
-/

@[expose] public noncomputable section
namespace SingleControl.Inlet.Band
open Set Filter Planar.ArcControl LocalizedBoundary.Spatial
open SingleControl.Packet
open scoped Topology ContDiff

variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p : Densities c} {t : ℝ}
  (B : Band p t) (i j : Fibre p t) {u l r : ℝ} {φ Y : ℝ → ℝ}
  {P : Type} {V : P → ℝ → ℝ × ℝ}

/-- Weight for the actual vorticity trace, which may change sign or vanish. -/
def signedWeight (φ : ℝ → ℝ) (u : ℝ) := weight p φ (B.a i u)

def SignedTied (φ Y : ℝ → ℝ) (V : P → ℝ → ℝ × ℝ) (L : Finset P) (u : ℝ) : Prop :=
  B.signedWeight i φ u = B.signedWeight j φ u ∧ B.Xtest i Y u = B.Xtest j Y u ∧
    ∀ k ∈ L, B.probe i (V k) u = B.probe j (V k) u

theorem signedWeight_continuous (hφ : Continuous φ) :
    ContinuousOn (B.signedWeight i φ) (Ioo B.low B.high) := by
  have hd := p.smooth_u.continuous_deriv (by simp)
  exact ((hφ.mul hd).mul hd.abs).comp_continuousOn (B.smooth i).continuousOn

theorem absolute_slope (hu : u ∈ Ioo B.low B.high)
    (hx : B.Xtest i Y u = B.Xtest j Y u) :
    |deriv p.u (B.a j u)| = |deriv p.u (B.a i u)| :=
  mul_left_cancel₀ (neg_ne_zero.mpr (B.positive.trans hu.1).ne')
    (congrArg Prod.snd hx.symm)

private theorem ratio_constant (hs : Ioo l r ⊆ Ioo B.low B.high)
    (hx : EqOn (B.Xtest i Y) (B.Xtest j Y) (Ioo l r)) :
    ∃ e : ℝ, (e = 1 ∨ e = -1) ∧
      ∀ s ∈ Ioo l r, deriv p.u (B.a j s) = e * deriv p.u (B.a i s) := by
  let d (k : Fibre p t) := fun s => deriv p.u (B.a k s)
  have hd (k) : ContinuousOn (d k) (Ioo l r) :=
    ((p.smooth_u.continuous_deriv (by simp)).comp_continuousOn (B.smooth k).continuousOn).mono hs
  have hc := (hd j).div (hd i) (fun _ h => B.slope_ne i (hs h))
  have hm : MapsTo (d j / d i) (Ioo l r) ({1,-1} : Set ℝ) := by
    intro s h
    have h₁ : |d j s / d i s| = 1 := by
      rw [abs_div, show |d j s| = |d i s| from B.absolute_slope i j (hs h) (hx h),
        div_self (abs_ne_zero.mpr (B.slope_ne i (hs h)))]
    exact (abs_eq zero_le_one).mp h₁
  obtain ⟨e, he, h⟩ := isPreconnected_Ioo.eqOn_const_of_mapsTo
    (show ({1,-1} : Set ℝ).Finite by simp).isDiscrete hc hm ⟨1,by simp⟩
  exact ⟨e, he, fun s hu => (div_eq_iff (B.slope_ne i (hs hu))).mp (h hu)⟩

private theorem offset_signed {e : ℝ} (he : e = 1 ∨ e = -1)
    (hs : Ioo l r ⊆ Ioo B.low B.high)
    (h : ∀ s ∈ Ioo l r, deriv p.u (B.a j s) = e * deriv p.u (B.a i s)) :
    ∃ d : ℝ, ∀ s ∈ Ioo l r, B.a j s = e * B.a i s + d := by
  have hd (k : Fibre p t) := ((B.smooth k).differentiableOn (by simp)).mono hs
  obtain ⟨d,hconst⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo
    ((hd j).sub ((hd i).const_mul e)) (by
      intro u hu
      have hdi := (hd i).differentiableAt (isOpen_Ioo.mem_nhds hu)
      have hdj := (hd j).differentiableAt (isOpen_Ioo.mem_nhds hu)
      have hh : deriv (B.a j) u = e * deriv (B.a i) u := by
        apply mul_left_cancel₀ (B.slope_ne j (hs hu))
        rw [B.inverse_slope j (hs hu), h u hu, mul_mul_mul_comm,
          B.inverse_slope i (hs hu)]
        rcases he with rfl|rfl <;> simp
      exact (hdj.hasDerivAt.sub (hdi.hasDerivAt.const_mul e)).deriv.trans (sub_eq_zero.mpr hh))
  exact ⟨d,fun u hu => sub_eq_iff_eq_add'.mp (hconst u hu)⟩

/-- The sign also fixes the tangential response of every probe. The
inward response has no sign change. -/
structure SignedCopies (φ Y : ℝ → ℝ) (V : P → ℝ → ℝ × ℝ) (l r e d : ℝ) : Prop where
  orientation : e = 1 ∨ e = -1
  sign : ∀ s ∈ Ioo l r, Real.sign (deriv p.u (B.a j s) / deriv p.u (B.a i s)) = e
  offset : ∀ s ∈ Ioo l r, B.a j s = e * B.a i s + d
  slope : ∀ s ∈ Ioo l r, deriv p.u (B.a j s) = e * deriv p.u (B.a i s)
  trace : ∀ s ∈ Ioo l r, φ (B.a j s) = e * φ (B.a i s)
  tangential : ∀ s ∈ Ioo l r, Y (B.a j s) = e * Y (B.a i s)
  probes : ∀ s ∈ Ioo l r, ∀ k, V k (B.a j s) = (e * (V k (B.a i s)).1, (V k (B.a i s)).2)


private theorem fix_sign {x y e : ℝ} (he : e = 1 ∨ e = -1) (h : x = e * y) : y = e * x := by
  rw [h, ← mul_assoc]
  rcases he with rfl | rfl <;> simp

theorem signed_copies (hs : Ioo l r ⊆ Ioo B.low B.high)
    (hw : EqOn (B.signedWeight i φ) (B.signedWeight j φ) (Ioo l r))
    (hx : EqOn (B.Xtest i Y) (B.Xtest j Y) (Ioo l r))
    (hv : ∀ k, EqOn (B.probe i (V k)) (B.probe j (V k)) (Ioo l r)) :
    ∃ e d : ℝ, B.SignedCopies i j φ Y V l r e d := by
  obtain ⟨e, he, h⟩ := B.ratio_constant i j hs hx
  obtain ⟨d, hd⟩ := B.offset_signed i j he hs h
  refine ⟨e,d,he,?_,hd,h,?_,?_,?_⟩
  · intro s hu
    rw [h s hu, mul_div_cancel_right₀ _ (B.slope_ne i (hs hu))]
    rcases he with rfl | rfl <;> simp [Real.sign_neg]
  · intro s hu
    have eq := hw hu
    simp only [signedWeight, weight, B.absolute_slope i j (hs hu) (hx hu)] at eq
    have eq' := mul_right_cancel₀ (abs_ne_zero.mpr (B.slope_ne i (hs hu))) eq
    rw [h s hu, ← mul_assoc, mul_comm _ e] at eq'
    exact fix_sign he (mul_right_cancel₀ (B.slope_ne i (hs hu)) eq')
  · intro s hu
    have eq : -deriv p.u (B.a i s) * Y (B.a i s) =
        -deriv p.u (B.a j s) * Y (B.a j s) := congrArg Prod.fst (hx hu)
    rw [h s hu, neg_mul, neg_mul, neg_inj, mul_comm e, mul_assoc] at eq
    exact fix_sign he (mul_left_cancel₀ (B.slope_ne i (hs hu)) eq)
  · intro s hu k
    have eq := hv k hu
    simp only [probe, Prod.mk.injEq, B.absolute_slope i j (hs hu) (hx hu)] at eq
    obtain ⟨eq₁, eq₂⟩ := eq
    rw [h s hu, mul_comm e, mul_assoc] at eq₁
    exact Prod.ext (fix_sign he (mul_left_cancel₀ (B.slope_ne i (hs hu)) eq₁))
      (mul_left_cancel₀ (abs_ne_zero.mpr (B.slope_ne i (hs hu))) eq₂).symm

/-- One finite list decides every tied pair for an arbitrary family of
probes. A tie at one height then holds for every probe throughout the
selected subband, with a single sign and displacement for each pair. -/
theorem signed_selection {U : Set ℝ} (ho : IsOpen U) (hn : U.Nonempty)
    (hs : U ⊆ Ioo B.low B.high) (hφ : Continuous φ)
    (hY : ContinuousOn Y (Ioo 0 c.L)) (hV : ∀ k, ContinuousOn (V k) (Ioo 0 c.L)) :
    ∃ l r : ℝ, l < r ∧ Ioo l r ⊆ U ∧ ∃ L : Finset P, ∀ i j,
      (EqOn (B.signedWeight i φ) (B.signedWeight j φ) (Ioo l r) ∨
        ∀ u ∈ Ioo l r, B.signedWeight i φ u ≠ B.signedWeight j φ u) ∧
      ∀ s ∈ Ioo l r, B.SignedTied i j φ Y V L s →
        (∀ u ∈ Ioo l r, ∀ M : Finset P, B.SignedTied i j φ Y V M u) ∧
        ∃ e d : ℝ, B.SignedCopies i j φ Y V l r e d := by
  let _ : Fintype (Fibre p t) :=
    (finite_level p (B.positive.trans B.centre.1) (B.regular t B.centre)).fintype
  obtain ⟨l,r,hl,hi,L,_,h⟩ := stable ho hn
    (fun i => (B.signedWeight_continuous i hφ).mono hs)
    (fun i => (B.X_continuous i hY).mono hs)
    (fun k i => (B.probe_continuous i (hV k)).mono hs)
  refine ⟨l,r,hl,hi,L,fun i j => ⟨(h i j).1,?_⟩⟩
  rintro s hu ⟨hw,hx,hv⟩
  obtain ⟨hw',hx',hv'⟩ := h i j
  have ew := hw'.resolve_right (fun hh => hh s hu hw)
  have ex := hx'.resolve_right (fun hh => hh s hu hx)
  have ev := hv'.complete hu hv
  exact ⟨fun _ h _ => ⟨ew h, ex h, fun k _ => ev k h⟩,
    B.signed_copies i j (hi.trans hs) ew ex ev⟩

end SingleControl.Inlet.Band
