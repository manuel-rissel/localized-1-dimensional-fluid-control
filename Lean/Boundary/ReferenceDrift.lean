module

public import Boundary.Parts
public import Boundary.ReferenceVelocity
public import Boundary.ReferenceArc
import Boundary.ProgramBounds

/-!
# Error in the prescribed drift

On the fast time scale the incoming signal, the incoming wall response
and the bulk velocity all have a factor δ. Only the velocity reconstructed
from the reversal response lacks that factor. We retain its actual
essential bound as a function of time.
-/

@[expose] public noncomputable section

variable [spatialPair : LocalizedBoundary.GatePair]

namespace LocalizedBoundary
open Set Spatial MeasureTheory Filter

variable {Ω Γ : Set Plane} {c : Chart Ω Γ} {w : HarmonicLifts c}
local notation "μ" => volume.restrict Ω

private theorem split_motion (l : TraceLifts w) {δ S τ t : ℝ} {n : ℕ}
    {α β : ℝ → ℝ} {a : Plane → ℝ} {r : ℝ → Scalar Ω} {i z o : Scalar Ω}
    (hδ : 0 < δ) (ha : δ * α τ = leading S n t)
    (hb : β τ = incoming a S n t - δ⁻¹ * outgoing S n t)
    (hp : r τ + β τ • l.scalar.value = z + i - δ⁻¹ • o) :
    ∀ᵐ y ∂μ, ((δ • (l.motion α β r τ).val 0 : H Ω) y) - referenceVelocity w S n t y =
      δ • (incoming a S n t • l.velocity.second.val 0 y +
        curlVelocity w.mean.dom i y + curlVelocity w.mean.dom z y) -
        curlVelocity w.mean.dom o y := by
  let X := l.velocity.first.val 0
  let Y := l.velocity.second.val 0
  let K := curlVelocity w.mean.dom
  let P := leading S n t • X - outgoing S n t • Y
  let Q := incoming a S n t • Y + K i + K z
  have he : δ • (l.motion α β r τ).val 0 = P + (δ • Q - K o) := by
    change δ • (α τ • X + β τ • Y + K (r τ + β τ • l.scalar.value)) = _
    unfold P Q
    rw [hp,map_sub,map_add,map_smul,hb,← ha]
    simp only [smul_add,smul_sub,sub_smul,mul_smul,smul_inv_smul₀ hδ.ne']
    abel
  have hP : ⇑P =ᵐ[μ] referenceVelocity w S n t := by
    filter_upwards [ae_restrict_mem w.mean.dom.isOpen.measurableSet,l.first_ae,l.second_ae,
      Lp.coeFn_sub (leading S n t • X) (outgoing S n t • Y),
      Lp.coeFn_smul (leading S n t) X,Lp.coeFn_smul (outgoing S n t) Y]
      with y hy hx hz hsub hX hY
    unfold P
    rw [hsub,Pi.sub_apply,hX,hY,Pi.smul_apply,Pi.smul_apply,
      referenceVelocity_eq w S n t (subset_closure hy)]
    unfold X Y
    rw [hx,hz]
  rw [he]
  filter_upwards [hP,Lp.coeFn_add P (δ • Q - K o),Lp.coeFn_sub (δ • Q) (K o),
    Lp.coeFn_smul δ Q,Lp.coeFn_add (incoming a S n t • Y + K i) (K z),
    Lp.coeFn_add (incoming a S n t • Y) (K i),Lp.coeFn_smul (incoming a S n t) Y]
    with y hy h1 h2 h3 h4 h5 h6
  rw [h1,Pi.add_apply,h2,Pi.sub_apply,h3,Pi.smul_apply,hy,add_sub_cancel_left]
  unfold Q
  rw [h4,Pi.add_apply,h5,Pi.add_apply,h6,Pi.smul_apply]

omit spatialPair in
private theorem velocity_size_mem {S R : ℝ} {U : ℝ → H Ω}
    (hc : ContinuousOn U (Icc 0 S)) (hR : 0 ≤ R)
    (hb : ∀ t ∈ Icc 0 S, ∀ᵐ y ∂μ, ‖U t y‖ ≤ R) :
    MemLp (fun t => velocitySize (U t)) 2 (volume.restrict (Icc 0 S)) := by
  apply MemLp.of_bound (velocitySize_integrable hc hR hb).aestronglyMeasurable R
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [Real.norm_of_nonneg (velocitySize_nonneg _)]
  exact velocitySize_le hR (hb t ht)

omit spatialPair in
private theorem drift_error_bound {δ a B R N m v : ℝ} {Y I Z O : Vec}
    (hδ : 0 < δ) (hB : 0 ≤ B) (hR : 0 ≤ R) (hN : 0 ≤ N)
    (hm : 0 ≤ m) (hv : 0 ≤ v) (ha : |a| ≤ B)
    (hY : ‖Y‖ ≤ R) (hI : ‖I‖ ≤ N) (hZ : ‖Z‖ ≤ m) (hO : ‖O‖ ≤ v) :
    ‖δ • (a • Y + I + Z) - O‖ ≤ (1 + (B*R + N)) * (δ * (1 + m) + v) := by
  have h0 := add_nonneg (mul_nonneg hB hR) hN
  have h1 : ‖a • Y‖ ≤ B*R := by
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul ha hY (norm_nonneg _) hB
  have h2 := (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h1 hI)) hZ)
  calc
    _ ≤ ‖δ • (a • Y + I + Z)‖ + ‖O‖ := norm_sub_le _ _
    _ ≤ δ * (B*R + N + m) + v := by
      rw [norm_smul,Real.norm_of_nonneg hδ.le]
      exact add_le_add (mul_le_mul_of_nonneg_left h2 hδ.le) hO
    _ ≤ _ := by
      rw [mul_add (1 + (B*R + N)),mul_left_comm _ δ]
      exact add_le_add (mul_le_mul_of_nonneg_left
        (by linarith [mul_nonneg h0 hm]) hδ.le) (by linarith [mul_nonneg h0 hv])


omit spatialPair in
private theorem wall_bound (dom : Domain Ω Γ) {D : Drift Ω} {κ S M : ℝ}
    {i : ℝ → Scalar Ω} {I : ℝ → H Ω} {f : ℝ → Plane → ℝ}
    (hk : 0 ≤ κ) (p : WallPath κ S D i I f) (hi : i 0 = 0) (hM : 0 ≤ M)
    (hf : ∀ t ∈ Icc 0 S, ∀ y ∈ frontier Ω, |f t y| ≤ M) (t : ℝ) (ht : t ∈ Icc 0 S) :
    ∀ᵐ y ∂μ, |i t y| ≤ M := by
  apply p.bound_abs dom hk _ ((ae_restrict_mem measurableSet_Icc).mono hf) ht
  rw [hi]
  filter_upwards [Lp.coeFn_zero ℝ 2 μ] with x hx
  simpa only [hx,Pi.zero_apply,abs_zero] using hM

theorem near_drift (l : TraceLifts w) {ν S : ℝ} (hthin : ThinVelocity w.mean.dom)
    (hν : 0 < ν) (hS : 0 < S) (n : ℕ) {B M : ℝ} (hB : 0 ≤ B) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {δ b : ℝ} {F : ℝ → H Ω} {x : X Ω} {α β : ℝ → ℝ}
      {a : Plane → ℝ} {u : H Ω} {z v : ℝ → Scalar Ω} {D : Drift Ω} {i o : ℝ → Scalar Ω}
      {m : ℝ → ℝ}, 0 < δ → IsSchedule Profiles.ρ a S b δ n α β →
      tsupport a ⊆ Ioo 0 S ×ˢ Ioo (1/2) (3/4) →
      (∀ t, |incoming a S n t| ≤ B) → (∀ t y, |incoming a S n t * l.scalar.ζ y| ≤ M) →
      Parts l ν b S δ F x α β a n u z v D i o → CurlBound w.mean.dom S z m →
      NearDrift D (referenceVelocity w S n)
        (fun t => δ*(1+m t) + velocitySize (curlVelocity w.mean.dom (o t))) C S := by
  obtain ⟨A,hA,hK⟩ := hthin
  have hglobal {k : ℝ} (hk : 0 ≤ k) {p : Scalar Ω} (hp : ∀ᵐ y ∂μ, |p y| ≤ k) :
      ∀ᵐ y ∂μ, ‖curlVelocity w.mean.dom p y‖ ≤ A*k := by
    simpa only [mul_zero,zero_add] using
      hK 0 k k le_rfl hk hk p hp (hp.mono (fun _ hy _ => hy))
  let Y := w.first.second w.mean.meanStream
  have hc : Continuous (fun y => vector (Extension.field Y.ψ y)) :=
    vectorEquiv.continuous.comp (Extension.field_smooth Y.smooth).continuous
  obtain ⟨R,hR⟩ := w.mean.dom.bounded.isCompact_closure.exists_bound_of_continuousOn
    hc.continuousOn
  obtain ⟨y,hy⟩ := w.mean.dom.nonempty
  have hR0 := (norm_nonneg _).trans (hR y (subset_closure hy))
  have hY : ∀ᵐ y ∂μ, ‖l.velocity.second.val 0 y‖ ≤ R := by
    filter_upwards [ae_restrict_mem w.mean.dom.isOpen.measurableSet,l.second_ae] with x hx he
    rw [he]
    exact hR x (subset_closure hx)
  obtain ⟨N,hN,hout⟩ := outgoing_bound l.scalar S n
  refine ⟨1 + (B*R + A*M),by positivity,?_⟩
  intro δ b F x α β a u z v D i o m hδ hs ha hinc hin hp hm
  obtain ⟨⟨s,_,he,hd⟩,_,⟨I,pi,hi⟩,⟨O,po,ho⟩,_⟩ := hp
  have hk := (mul_pos hδ hν).le
  have hv (t : ℝ) (ht : t ∈ Icc 0 S) :
      ∀ᵐ y ∂μ, ‖curlVelocity w.mean.dom (o t) y‖ ≤ A*N :=
    hglobal hN (wall_bound w.mean.dom hk po ho hN hout t ht)
  constructor
  · have hmem := velocity_size_mem
      ((curlVelocity w.mean.dom).continuous.comp_continuousOn po.continuous)
      (mul_nonneg hA hN) hv
    exact (((memLp_const (1:ℝ)).add hm.1).const_mul δ).add hmem
  filter_upwards [ae_restrict_mem measurableSet_Icc,hd,hm.2] with t ht hD hz
  have hv0 := velocitySize_nonneg (curlVelocity w.mean.dom (o t))
  refine ⟨add_nonneg (mul_nonneg hδ.le (add_nonneg zero_le_one hz.1)) hv0,_,hD,?_⟩
  have hi' := wall_bound w.mean.dom hk pi hi hM (fun t _ y _ => hin t y) t ht
  have hsplit := split_motion l hδ (hs.leading_signal hS hδ t ht)
    (hs.split_signal ha hS hδ t ht) (he t ht)
  filter_upwards [hsplit,hY,hglobal hM hi',hz.2,velocitySize_bound (hv t ht)]
    with y hy hY' hI hZ hO
  rw [hy]
  exact drift_error_bound hδ hB hR0 (mul_nonneg hA hM) hz.1 hv0 (hinc t) hY' hI hZ hO

end LocalizedBoundary
