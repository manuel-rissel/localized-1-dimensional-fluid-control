module

public import Boundary.Free
public import Boundary.TimeTrace
public import Boundary.WeakResidual

/-!
# Joining a controlled trajectory to the unactuated final interval

The two weak momentum formulas have opposite velocity terms at the
joining time. On the two pieces we keep the same physical time variable
and the same force. The final H¹ jet of the first piece supplies both
the velocity and curl traces of the second.
-/

@[expose] public section

variable [spatialPair : LocalizedBoundary.GatePair]

noncomputable section
namespace LocalizedBoundary

open Set Filter MeasureTheory Spatial
open scoped Topology InnerProductSpace

variable {Ω Γ : Set Plane} {c : Chart Ω Γ} {a b ν T Δ τ : ℝ}
  {u₀ : H Ω} {F : ℝ → H Ω} {α β : ℝ → ℝ}

namespace Free

def splice {Y : Type*} (b : ℝ) (f g : ℝ → Y) := (Iic b).piecewise f g

omit spatialPair in
theorem splice_left {Y : Type*} {t : ℝ} (h : t ≤ b) (f g : ℝ → Y) :
    splice b f g t = f t := piecewise_eq_of_mem _ _ _ h

omit spatialPair in
theorem splice_right {Y : Type*} {t : ℝ} (h : b < t) (f g : ℝ → Y) :
    splice b f g t = g t := piecewise_eq_of_notMem _ _ _ (not_le.mpr h)

omit spatialPair in
theorem splice_continuous {Y : Type*} [TopologicalSpace Y] {f g : ℝ → Y}
    {J : Set ℝ} (hf : ContinuousOn f (J ∩ Iic b)) (hg : ContinuousOn g (J ∩ Ici b))
    (hm : f b = g b) : ContinuousOn (splice b f g) J := by
  apply ContinuousOn.piecewise
  · rintro t ⟨_,ht⟩
    rw [frontier_Iic, Set.mem_singleton_iff] at ht
    exact ht.symm ▸ hm
  · rwa [closure_Iic]
  · rwa [compl_Iic, closure_Ioi]

omit spatialPair in
theorem split_measure (ha : a ≤ b) (hb : b ≤ T) :
    volume.restrict (Ioo a T) = (volume.restrict (Ioo a b) + volume.restrict (Ioo b T)) := by
  simp only [Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  rw [← Ioc_union_Ioc_eq_Ioc ha hb, Measure.restrict_union _ measurableSet_Ioc]
  exact disjoint_left.mpr fun _ h₁ h₂ => (not_lt_of_ge h₁.2) h₂.1

omit spatialPair in
theorem splice_memLp {Y : Type*} [NormedAddCommGroup Y] {f g : ℝ → Y}
    (hb : b ≤ T) (hf : MemLp f 2 (volume.restrict (Ioo a b)))
    (hg : MemLp g 2 (volume.restrict (Ioo b T))) :
    MemLp (splice b f g) 2 (volume.restrict (Ioo a T)) := by
  have left : MemLp (splice b f g) 2 (volume.restrict (Ioo a b)) :=
    (memLp_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioo
      (fun _ ht => splice_left ht.2.le f g))).mpr hf
  have right : MemLp (splice b f g) 2 (volume.restrict (Ioo b T)) :=
    (memLp_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioo
      (fun _ ht => splice_right ht.1 f g))).mpr hg
  rcases le_total a b with ha|ha
  · rw [split_measure ha hb]
    refine (memLp_two_iff_integrable_sq_norm
      (left.aestronglyMeasurable.add_measure right.aestronglyMeasurable)).mpr ?_
    exact ((memLp_two_iff_integrable_sq_norm left.aestronglyMeasurable).mp left).add_measure
      ((memLp_two_iff_integrable_sq_norm right.aestronglyMeasurable).mp right)
  · exact right.mono_measure (Measure.restrict_mono_set _ (Ioo_subset_Ioo ha le_rfl))

/-- The weak momentum integral, including the boundary term in time. -/
def Tested {Ω : Set Plane} (J : Set ℝ) (r : ℝ → Plane → ℝ) (z : ℝ) : Prop :=
  (∀ᵐ t ∂volume.restrict J, IntegrableOn (r t) Ω) ∧
  IntegrableOn (fun t => ∫ x in Ω, r t x) J ∧ (∫ t in J, ∫ x in Ω, r t x) = z

omit spatialPair in
theorem Tested.join {l r m : ℝ → Plane → ℝ} {q : ℝ}
    (hl : Tested (Ω := Ω) (Ioo a b) l (-q)) (hr : Tested (Ω := Ω) (Ioo b T) r q)
    (ha : a ≤ b) (hb : b ≤ T) (el : EqOn m l (Ioo a b)) (er : EqOn m r (Ioo b T)) :
    Tested (Ω := Ω) (Ioo a T) m 0 := by
  have h₁ : EqOn (fun t => ∫ x in Ω, m t x) (fun t => ∫ x in Ω, l t x) (Ioo a b) :=
    fun t ht => by simp only [el ht]
  have h₂ : EqOn (fun t => ∫ x in Ω, m t x) (fun t => ∫ x in Ω, r t x) (Ioo b T) :=
    fun t ht => by simp only [er ht]
  have il := (integrableOn_congr_fun h₁ measurableSet_Ioo).mpr hl.2.1
  have ir := (integrableOn_congr_fun h₂ measurableSet_Ioo).mpr hr.2.1
  unfold Tested IntegrableOn
  rw [split_measure ha hb, ae_add_measure_iff, integral_add_measure il ir]
  refine ⟨⟨?_,?_⟩,Integrable.add_measure il ir,?_⟩
  · filter_upwards [hl.1,ae_restrict_mem measurableSet_Ioo] with t ht hm
    rwa [el hm]
  · filter_upwards [hr.1,ae_restrict_mem measurableSet_Ioo] with t ht hm
    rwa [er hm]
  · rw [setIntegral_congr_fun measurableSet_Ioo h₁, setIntegral_congr_fun measurableSet_Ioo h₂,
      hl.2.2,hr.2.2,neg_add_cancel]


/-- Testing a controlled solution up to its last time. The time test need
not vanish at the join. -/
def TerminalFormula (T : ℝ) (s : Solution c ν b F α β) : Prop :=
  ∀ φ : Plane → Vec, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    (∀ x, divergence φ x = 0) →
    ∀ χ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ → tsupport χ ⊆ Ioo 0 T →
      Tested (Ω := Ω) (Ioo 0 b) (fun t => residual ν (s.U t) (s.u t) (F t) φ χ t)
        (-(χ b * ∫ x in Ω, ⟪s.U b x, φ x⟫_ℝ))

omit spatialPair in
theorem multiply_test {U : ℝ → H Ω} {u : ℝ → H1 Ω}
    {φ : Plane → Vec} {χ θ : ℝ → ℝ} (hf : MemLp φ 2 (volume.restrict Ω))
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hc : ContDiff ℝ (⊤ : ℕ∞) θ)
    (hx : ∀ t, IntegrableOn (residual ν (U t) (u t) (F t) φ χ t) Ω)
    (hm : (∫ t in Ioo a b, ∫ x in Ω, residual ν (U t) (u t) (F t) φ (χ * θ) t x) = 0) :
    (∫ t in Ioo a b, θ t * (∫ x in Ω, residual ν (U t) (u t) (F t) φ χ t x) +
      -deriv θ t * (χ t * ∫ x in Ω, ⟪U t x, φ x⟫_ℝ)) = 0 := by
  refine Eq.trans (integral_congr_ae (Eventually.of_forall ?_)) hm
  intro t
  let R := residual ν (U t) (u t) (F t) φ χ t
  have hi' := (velocity_pairing hf (U t)).1
  have he : residual ν (U t) (u t) (F t) φ (χ * θ) t =
      fun x => θ t * R x + -deriv θ t * (χ t * ⟪U t x, φ x⟫_ℝ) := by
    funext x
    simp only [R, Spatial.residual, deriv_mul (hχ.differentiable (by simp) t)
      (hc.differentiable (by simp) t),Pi.mul_apply]
    ring
  rw [he,integral_add ((hx t).const_mul _) ((hi'.const_mul _).const_mul _)]
  simp only [integral_const_mul]


theorem terminalFormula {s : Solution c ν b F α β} (hb : 0 < b)
    (hF : MemLp F 2 (volume.restrict (Icc 0 b))) : TerminalFormula T s := by
  intro φ hφ hk hs hd χ hχ hk' hs'
  have hpair := residual_pairable (ν := ν) s.continuous s.energy hF hφ hk hχ
  have hx := Filter.Eventually.of_forall (f := ae (volume.restrict (Ioo 0 b))) hpair.1
  have ht := hpair.2.mono_set Ioo_subset_Icc_self
  have hf : MemLp φ 2 (volume.restrict Ω) := hφ.continuous.memLp_of_hasCompactSupport hk
  let q := fun t => χ t * ∫ x in Ω, ⟪s.U t x, φ x⟫_ℝ
  have hq : ContinuousOn q (Icc 0 b) := by
    simp only [q,(velocity_pairing hf _).2]
    exact hχ.continuous.continuousOn.mul (s.continuous.inner continuousOn_const)
  refine ⟨hx,ht,terminal_trace hb ht hq ?_⟩
  intro δ hδ
  have hc := cutoff_smooth b δ
  have hm := s.momentum φ hφ hk hs hd (χ * cutoff b δ) (hχ.mul hc) hk'.mul_right
    (cutoff_support hδ hs')
  exact multiply_test hf hχ hc hpair.1 hm.2.2

/-- A free trajectory on [b,T] with a strong initial field. Its momentum
identity uses only tests supported inside (b,T). -/
structure Segment (c : Chart Ω Γ) (ν b T : ℝ) (F : ℝ → H Ω) (z : X Ω) where
  U : ℝ → H Ω
  u : ℝ → H1 Ω
  ω : ℝ → Scalar Ω
  Dω : Fin 2 → ℝ → Scalar Ω
  initial : U b = val Ω z
  initial_curl : ω b = curl Ω z
  continuous : ContinuousOn U (Icc b T)
  energy : MemLp u 2 (volume.restrict (Ioo b T))
  value : ∀ t ∈ Ioc b T, (u t).val 0 = U t
  curl : ∀ t ∈ Ioc b T, IsCurl (u t) (ω t)
  curl_continuous : ContinuousOn ω (Icc b T)
  curl_energy : ∀ i, MemLp (Dω i) 2 (volume.restrict (Ioo b T))
  normal : ∀ t ∈ Icc b T, U t ∈ Solenoidal Ω
  vorticity : ∀ᵐ t ∂volume.restrict (Ioo b T),
    VorticityTrace c 0 (ω t) (fun i => Dω i t)
  momentum : ∀ φ : Plane → Vec, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    (∀ x, divergence φ x = 0) →
    ∀ χ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ → tsupport χ ⊆ Ioo b T →
      (∫ t in Ioo b T, ∫ x in Ω, residual ν (U t) (u t) (F t) φ χ t x) = 0

variable {z : X Ω} {s : Solution c ν b F α β} {r : Segment c ν b T F z}

theorem Segment.initialFormula (r : Segment c ν b T F z) (hbT : b < T)
    (hF : MemLp F 2 (volume.restrict (Icc b T))) : ∀ φ : Plane → Vec, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    (∀ x, divergence φ x = 0) →
    ∀ χ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ → tsupport χ ⊆ Ioo 0 T →
      Tested (Ω := Ω) (Ioo b T) (fun t => residual ν (r.U t) (r.u t) (F t) φ χ t)
        (χ b * ∫ x in Ω, ⟪r.U b x, φ x⟫_ℝ) := by
  intro φ hφ hk hs hd χ hχ hk' hs'
  have hpair := residual_pairable (ν := ν) r.continuous r.energy hF hφ hk hχ
  have hx := Filter.Eventually.of_forall (f := ae (volume.restrict (Ioo b T))) hpair.1
  have ht := hpair.2.mono_set Ioo_subset_Icc_self
  have hf : MemLp φ 2 (volume.restrict Ω) := hφ.continuous.memLp_of_hasCompactSupport hk
  let q := fun t => χ t * ∫ x in Ω, ⟪r.U t x, φ x⟫_ℝ
  have hq : ContinuousOn q (Icc b T) := by
    simp only [q,(velocity_pairing hf _).2]
    exact hχ.continuous.continuousOn.mul (r.continuous.inner continuousOn_const)
  refine ⟨hx,ht,initial_trace hbT hpair.2 hq ?_⟩
  intro δ hδ
  have hc := initialCutoff_smooth b T δ
  have hm := r.momentum φ hφ hk hs hd (χ * initialCutoff b T δ) (hχ.mul hc) hk'.mul_right
    (initialCutoff_support hδ hs')
  exact multiply_test hf hχ hc hpair.1 hm

theorem splice_momentum (h : TerminalFormula T s) (hb : 0 ≤ b) (hbT : b < T)
    (hF : MemLp F 2 (volume.restrict (Icc b T)))
    (hU : s.U b = r.U b) :
    Momentum ν T (splice b s.U r.U) (splice b s.u r.u) F := by
  intro φ hφ hk hs hd χ hχ hk' hs'
  have hr := r.initialFormula hbT hF φ hφ hk hs hd χ hχ hk' hs'
  rw [← hU] at hr
  apply Tested.join (Ω := Ω) (h φ hφ hk hs hd χ hχ hk' hs') hr hb hbT.le
  · intro t ht
    simp only [splice_left ht.2.le]
  · intro t ht
    simp only [splice_right ht.1]

theorem splice_vorticity (s : Solution c ν b F α β) (r : Segment c ν b T F z)
    (hb : 0 ≤ b) (hbT : b ≤ T) (hβ : tsupport β ⊆ Iic b) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), VorticityTrace c (β t)
      (splice b s.ω r.ω t) (fun i => splice b (s.Dω i) (r.Dω i) t) := by
  rw [split_measure hb hbT, ae_add_measure_iff]
  constructor
  · filter_upwards [s.vorticity,ae_restrict_mem measurableSet_Ioo] with t ht hm
    simpa only [splice_left hm.2.le] using ht
  · filter_upwards [r.vorticity,ae_restrict_mem measurableSet_Ioo] with t ht hm
    have hv : β t = 0 := Function.notMem_support.mp
      (fun hn => not_le.mpr hm.1 (hβ (subset_tsupport β hn)))
    simpa only [splice_right hm.1,hv] using ht

/-- The joined solution satisfies all velocity, vorticity, wall, time
regularity and momentum requirements in the original solution predicate. -/
def concatenate (s : Solution c ν b F α β) (r : Segment c ν b T F z)
    (h : TerminalFormula T s) (hb : 0 ≤ b) (hbT : b < T)
    (hF : MemLp F 2 (volume.restrict (Icc b T)))
    (hα : tsupport α ⊆ Iic b) (hβ : tsupport β ⊆ Iic b)
    (hU : s.U b = r.U b) (hω : s.ω b = r.ω b) :
    Solution c ν T F α β where
  U := splice b s.U r.U
  u := splice b s.u r.u
  ω := splice b s.ω r.ω
  Dω i := splice b (s.Dω i) (r.Dω i)
  continuous := splice_continuous (s.continuous.mono (fun _ ht => ⟨ht.1.1,ht.2⟩))
    (r.continuous.mono (fun _ ht => ⟨ht.2,ht.1.2⟩)) hU
  energy := splice_memLp hbT.le s.energy r.energy
  value := by
    intro t ht
    rcases le_or_gt t b with he|he
    · simpa only [splice_left he] using s.value t ⟨ht.1,he⟩
    · simpa only [splice_right he] using r.value t ⟨he,ht.2⟩
  curl := by
    intro t ht
    rcases le_or_gt t b with he|he
    · simpa only [splice_left he] using s.curl t ⟨ht.1,he⟩
    · simpa only [splice_right he] using r.curl t ⟨he,ht.2⟩
  curl_continuous := splice_continuous (s.curl_continuous.mono (fun _ ht => ⟨ht.1.1,ht.2⟩))
    (r.curl_continuous.mono (fun _ ht => ⟨ht.2,ht.1.2⟩)) hω
  curl_energy a ha i := splice_memLp hbT.le (s.curl_energy a ha i) (r.curl_energy i)
  momentum := splice_momentum h hb hbT hF hU
  normal := by
    intro t ht
    rcases le_or_gt t b with he|he
    · simpa only [splice_left he] using s.normal t ⟨ht.1,he⟩
    · have hz {γ : ℝ → ℝ} (hg : tsupport γ ⊆ Iic b) : γ t = 0 :=
        Function.notMem_support.mp fun hn => not_le.mpr he (hg (subset_tsupport γ hn))
      rw [hz hα, hz hβ, splice_right he, normalTrace_zero_iff]
      exact r.normal t ⟨he.le,ht.2⟩
  vorticity := splice_vorticity s r hb hbT.le hβ

end Free

/-- Local solution data. The two pieces of the trajectory are supplied
independently. The free motion satisfies the energy inequalities of the
appendix. No composition or continuation property is assumed. -/
def FreeIntervalData (c : Chart Ω Γ) (ν T Δ : ℝ) (_u₀ : H Ω) (F : ℝ → H Ω) : Prop :=
  ∃ S : ℝ → Solenoidal Ω → X Ω, Free.Stability T Δ F S ∧
    ∀ τ ∈ Ioo 0 Δ, ∀ z : X Ω, ∃ r : Free.Segment c ν (T-τ) T F z,
      r.U T = val Ω (S τ (Free.tangent z))

theorem FreeIntervalData.freeData (d : FreeIntervalData c ν T Δ u₀ F) (hT : Δ < T)
    (hF : MemLp F 2 (volume.restrict (Icc 0 T))) :
    FreeData c ν T Δ u₀ F := by
  obtain ⟨S,hs,hseg⟩ := d
  refine ⟨S, hs, ?_⟩
  rintro τ hτ α β _ _ h₁ h₂ z ⟨s,h0,he⟩
  have hb := sub_pos.mpr (hτ.2.trans hT)
  have hbT := sub_lt_self T hτ.1
  have hv := (s.value (T-τ) ⟨hb,le_rfl⟩).trans he
  have hn : (s.u (T-τ)).val 0 ∈ Solenoidal Ω := hv.symm ▸ val_mem Ω z
  let w : X Ω := ⟨(s.u (T-τ)).val, (s.u (T-τ)).property, hn⟩
  have hval : val Ω w = val Ω z := hv
  have htan : Free.tangent w = Free.tangent z := Subtype.ext hval
  have hw : curl Ω w = s.ω (T-τ) :=
    (isCurl_iff _ _).mp (s.curl (T-τ) ⟨hb,le_rfl⟩)
  obtain ⟨r,hr⟩ := hseg τ hτ w
  have hU := he.trans (hval.symm.trans r.initial.symm)
  have hω := hw.symm.trans r.initial_curl.symm
  have hf := hF.mono_measure (Measure.restrict_mono_set _ (Icc_subset_Icc le_rfl hbT.le))
  refine ⟨Free.concatenate s r (Free.terminalFormula hb hf)
    hb.le hbT (hF.mono_measure (Measure.restrict_mono_set _ (Icc_subset_Icc hb.le le_rfl)))
    h₁ h₂ hU hω, ?_, ?_⟩
  · exact (Free.splice_left hb.le s.U r.U).trans h0
  · rw [htan] at hr
    exact (Free.splice_right hbT s.U r.U).trans hr

theorem FreeIntervalData.continuation (d : FreeIntervalData c ν T Δ u₀ F)
    (hΔ : 0 < Δ) (hT : Δ < T) (hc : Function.Bijective (curl Ω))
    (hF : MemLp F 2 (volume.restrict (Icc 0 T))) :
    ∃ free, Continuation c ν T Δ u₀ F free :=
  (d.freeData hT hF).continuation hΔ hT hc hF

end LocalizedBoundary
