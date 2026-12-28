module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.ReturnCharacteristicData

@[expose] public section

/-!
# Mean and fixed spatial curl support of the actual return background

Every source velocity is the genuine Leray projection of a localized
zero-mean input.  Finite-word induction preserves the genuine Haar mean.
The curl is unchanged by its constructed gradient correction; all times
therefore share a fixed compact torus support inside the control region.
-/

noncomputable section

namespace FlowAnalysis.ReturnCharacteristicBackground

open Set Periodization LocalTorusForcing TorusFourier TorusSobolev TorusSmooth
open CoreTransportSobolev SmoothFlowWords ProjectedReturnTrajectory
open ReturnCharacteristicData GlobalVectorCalculus ActuatorMean

abbrev Plane := ℝ × ℝ

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

variable {ω : Set Torus}

theorem wordVelocity_smooth (w : Word (ω := ω)) (a t : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (wordVelocity LocalizedProjectedSpanning.velocity w a t) :=
  (wordVelocity_contDiff LocalizedProjectedSpanning.velocity
    LocalizedProjectedSpanning.velocity_contDiff w a).comp
      (contDiff_const.prodMk contDiff_id)

theorem planarSobolev_zero (m : ℕ) :
    planarSobolev m (fun _ : Plane => (0 : Plane)) contDiff_const (fun _ _ => rfl) = 0 := by
  simpa only [zero_smul] using planarSobolev_smul m (fun _ : Plane => (0 : Plane))
    contDiff_const (fun _ _ => rfl) 0

theorem wordVelocity_mean_zero (m : ℕ) (w : Word (ω := ω)) (a t : ℝ) :
    mean (planarSobolev m (wordVelocity LocalizedProjectedSpanning.velocity w a t)
      (wordVelocity_smooth w a t) (wordVelocity_periodic w a t)).1 = 0 := by
  induction w generalizing a with
  | nil =>
    change meanLinear (m : ℝ)
      (planarSobolev m (fun _ : Plane => (0 : Plane)) _ _) = 0
    rw [planarSobolev_zero, map_zero]
  | cons b w ih =>
    let hs := LocalizedProjectedSpanning.velocity_contDiff b.1.1
    let hw := wordVelocity_smooth w (a + 1) t
    change meanLinear (m : ℝ) (planarSobolev m (fun x =>
      letterCoefficient b a t • LocalizedProjectedSpanning.velocity b.1.1 x +
        wordVelocity LocalizedProjectedSpanning.velocity w (a + 1) t x) _ _) = 0
    rw [MixedLinearity.planarSobolev_add m _ _ (contDiff_const.fun_smul hs) hw
      (fun x k => congrArg (fun y : Plane => letterCoefficient b a t • y)
        (LocalizedProjectedSpanning.velocity_periodic b.1.1 x k))
      (wordVelocity_periodic w (a + 1) t), planarSobolev_smul, map_add, map_smul]
    change letterCoefficient b a t • mean (LocalizedProjectedSpanning.velocitySobolev m b.1.1).1 +
      mean (planarSobolev m (wordVelocity LocalizedProjectedSpanning.velocity w (a + 1) t)
        (wordVelocity_smooth w (a + 1) t) (wordVelocity_periodic w (a + 1) t)).1 = 0
    rw [LocalizedProjectedSpanning.velocity_mean_zero, ih, smul_zero, add_zero]

theorem U_mean_zero (d : Data ω) (m : ℕ) (t : ℝ) :
    mean (planarSobolev m (U d t) (U_slice_contDiff d t) (U_periodic d t)).1 = 0 := by
  change meanLinear (m : ℝ) (planarSobolev m (fun x => duration d.word •
    wordVelocity LocalizedProjectedSpanning.velocity d.word 0 (duration d.word * t) x) _ _) = 0
  rw [planarSobolev_smul m _ (wordVelocity_smooth d.word 0 (duration d.word * t))
    (wordVelocity_periodic d.word 0 (duration d.word * t)), map_smul,
    meanLinear_apply, wordVelocity_mean_zero, smul_zero]

def sourceRegion (s : LocalizedProjectedSpanning.Source ω) : Set Torus :=
  tsupport (vectorContinuous (LocalizedProjectedSpanning.inputSmooth s))

theorem sourceRegion_closed (s : LocalizedProjectedSpanning.Source ω) : IsClosed (sourceRegion s) :=
  isClosed_tsupport _

theorem sourceRegion_compact (s : LocalizedProjectedSpanning.Source ω) : IsCompact (sourceRegion s) :=
  (sourceRegion_closed s).isCompact

theorem sourceRegion_subset (s : LocalizedProjectedSpanning.Source ω) : sourceRegion s ⊆ ω :=
  LocalizedProjectedSpanning.input_tsupport_subset s

theorem input_tsupport_subset_sourceRegion (s : LocalizedProjectedSpanning.Source ω) :
    tsupport (LocalizedProjectedSpanning.input s) ⊆ toTorus ⁻¹' sourceRegion s := by
  apply closure_minimal _ ((sourceRegion_closed s).preimage toTorus_continuous)
  intro x hx
  apply subset_tsupport
  intro hz
  have h₁ := congrArg (fun z : FourierLeray.Coefficient => z 0) hz
  have h₂ := congrArg (fun z : FourierLeray.Coefficient => z 1) hz
  change ((LocalizedProjectedSpanning.input s x).1 : ℂ) = 0 at h₁
  change ((LocalizedProjectedSpanning.input s x).2 : ℂ) = 0 at h₂
  exact hx (Prod.ext (Complex.ofReal_eq_zero.mp h₁) (Complex.ofReal_eq_zero.mp h₂))

theorem source_curl_tsupport (s : LocalizedProjectedSpanning.Source ω) :
    tsupport (planarCurl (LocalizedProjectedSpanning.velocity s)) ⊆
      toTorus ⁻¹' sourceRegion s := by
  have he : planarCurl (LocalizedProjectedSpanning.velocity s) =
      planarCurl (LocalizedProjectedSpanning.input s) :=
    planarCurl_eq_of_gradient_decomposition (LocalizedProjectedSpanning.input_contDiff s)
      (GreenLerayProjection.projectionPotential_contDiff s.field s.smooth s.compact) rfl
  rw [he]
  exact (planarCurl_tsupport_subset _).trans (input_tsupport_subset_sourceRegion s)

def wordRegion : Word (ω := ω) → Set Torus
  | [] => ∅
  | b :: w => sourceRegion b.1.1 ∪ wordRegion w

theorem wordRegion_closed (w : Word (ω := ω)) : IsClosed (wordRegion w) := by
  induction w with
  | nil => exact isClosed_empty
  | cons b w ih => exact (sourceRegion_closed b.1.1).union ih

theorem wordRegion_compact (w : Word (ω := ω)) : IsCompact (wordRegion w) :=
  (wordRegion_closed w).isCompact

theorem wordRegion_subset (w : Word (ω := ω)) : wordRegion w ⊆ ω := by
  induction w with
  | nil => exact empty_subset _
  | cons b w ih => exact union_subset (sourceRegion_subset b.1.1) ih

theorem planarCurl_const_smul {v : Plane → Plane} (hv : ContDiff ℝ (⊤ : ℕ∞) v)
    (c : ℝ) (x : Plane) : planarCurl (fun y => c • v y) x = c * planarCurl v x := by
  change PhysicalStress.directional (fun y => c * (v y).2) (1, 0) x -
    PhysicalStress.directional (fun y => c * (v y).1) (0, 1) x = _
  rw [VortexTransport.directional_const_mul hv.snd,
    VortexTransport.directional_const_mul hv.fst]
  unfold planarCurl
  ring

theorem wordVelocity_curl_tsupport (w : Word (ω := ω)) (a t : ℝ) :
    tsupport (planarCurl (wordVelocity LocalizedProjectedSpanning.velocity w a t)) ⊆
      toTorus ⁻¹' wordRegion w := by
  induction w generalizing a with
  | nil =>
    apply (planarCurl_tsupport_subset _).trans
    simp [wordVelocity, tsupport, Function.support]
  | cons b w ih =>
    apply closure_minimal _ ((wordRegion_closed (b :: w)).preimage toTorus_continuous)
    intro x hx
    by_contra hn
    have h₁ : planarCurl (LocalizedProjectedSpanning.velocity b.1.1) x = 0 :=
      image_eq_zero_of_notMem_tsupport
        (fun h => hn (Or.inl (source_curl_tsupport b.1.1 h)))
    have h₂ : planarCurl (wordVelocity LocalizedProjectedSpanning.velocity w (a + 1) t) x = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hn (Or.inr (ih (a + 1) h)))
    apply hx
    change planarCurl (fun y => letterCoefficient b a t •
      LocalizedProjectedSpanning.velocity b.1.1 y +
        wordVelocity LocalizedProjectedSpanning.velocity w (a + 1) t y) x = 0
    rw [planarCurl_add (contDiff_const.fun_smul (LocalizedProjectedSpanning.velocity_contDiff b.1.1))
      (wordVelocity_smooth w (a + 1) t),
      planarCurl_const_smul (LocalizedProjectedSpanning.velocity_contDiff b.1.1),
      h₁, h₂, mul_zero, add_zero]

def backgroundRegion (d : Data ω) : Set Torus := wordRegion d.word

theorem backgroundRegion_compact (d : Data ω) : IsCompact (backgroundRegion d) :=
  wordRegion_compact d.word

theorem backgroundRegion_subset (d : Data ω) : backgroundRegion d ⊆ ω :=
  wordRegion_subset d.word

theorem U_curl_tsupport (d : Data ω) (t : ℝ) :
    tsupport (planarCurl (U d t)) ⊆ toTorus ⁻¹' backgroundRegion d := by
  apply closure_minimal _ ((wordRegion_closed d.word).preimage toTorus_continuous)
  intro x hx
  apply wordVelocity_curl_tsupport d.word 0 (duration d.word * t)
  apply subset_tsupport
  intro hz
  apply hx
  change planarCurl (fun y => duration d.word •
    wordVelocity LocalizedProjectedSpanning.velocity d.word 0 (duration d.word * t) y) x = 0
  rw [planarCurl_const_smul (wordVelocity_smooth d.word 0 (duration d.word * t)), hz, mul_zero]

theorem U_curl_joint_tsupport (d : Data ω) :
    tsupport (fun p : ℝ × Plane => planarCurl (U d p.1) p.2) ⊆
      tsupport (U d) ×ˢ (toTorus ⁻¹' backgroundRegion d) := by
  apply closure_minimal _ ((isClosed_tsupport (U d)).prod
    ((wordRegion_closed d.word).preimage toTorus_continuous))
  intro p hp
  constructor
  · apply subset_tsupport
    intro hz
    exact hp (by simp [hz, planarCurl, PhysicalStress.directional])
  · exact U_curl_tsupport d p.1 (subset_tsupport _ hp)

end FlowAnalysis.ReturnCharacteristicBackground
