module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.ForceProjection
public import ControlFoundations.EnergyLimit
public import ControlFoundations.TestDiffusion
public import ControlFoundations.TestTransport
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Stability of the weak velocity equation

The test derivatives are smooth and periodic. A spatial L² × L² pairing
with one bounded weight gives the nonlinear observable for every L²
velocity. Its continuity permits strong uniform limits in the velocity,
while the prescribed force needs only strong space-time L² convergence.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.WeakLimit

open Set Filter MeasureTheory FlowAnalysis Registry
open scoped ENNReal Topology

attribute [local irreducible] TorusSobolev.HasOrder

variable {ν T : ℝ} {uₙ hₙ : ℕ → ℝ → L2} {u h : ℝ → L2}

theorem solenoidal (hu : TendstoUniformlyOn uₙ u atTop (Icc 0 T))
    (hvel : ∀ n, ∀ t ∈ Icc 0 T, Velocity (uₙ n t)) : ∀ t ∈ Icc 0 T, Velocity (u t) := by
  intro t ht
  have hl := hu.tendsto_at ht
  constructor
  · apply (PeriodL2.isReal_pullback_iff period_pos _).mp
    apply RealSobolevReality.isClosed_isReal.mem_of_tendsto
      (((PeriodL2.pullback period_pos).continuous.tendsto _).comp hl)
    exact Eventually.of_forall fun n =>
      (PeriodL2.isReal_pullback_iff period_pos _).mpr (hvel n t ht).1
  · apply (ForceProjection.project_iff _).mp
    exact (isClosed_eq ForceProjection.project.continuous continuous_id).mem_of_tendsto hl
      (Eventually.of_forall fun n => (ForceProjection.project_iff _).mpr (hvel n t ht).2)

theorem continuous_diffusion (φ : C(Torus,Plane)) (hφ : IsSmooth φ) :
    Continuous (fun w => diffusion w φ) := by
  let F := PeriodL2.smooth period_pos (PeriodControl.laplacianField (WeakTest.spatial φ hφ))
  have he : (fun w => diffusion w φ) = Momentum.observation F := by
    funext w
    erw [Momentum.observation_apply,TestDiffusion.pairing_smooth_right]
    rfl
  rw [he]
  exact (Momentum.observation F).continuous

def coord (i : Fin 2) (w : L2) : Lp ℝ 2 haar := Complex.reCLM.compLp (w i)

theorem coord_continuous (i : Fin 2) : Continuous (coord i) :=
  (Complex.reCLM.compLpL 2 haar).continuous.comp
    (PiLp.continuous_apply 2 (fun _ : Fin 2 => Lp ℂ 2 haar) i)

theorem coord_ae (i : Fin 2) (w : L2) :
    ∀ᵐ q ∂haar, coord i w q = (w i q).re := Complex.reCLM.coeFn_compLp (w i)

theorem weighted_continuous (i j : Fin 2) (a : C(Torus,ℝ)) :
    Continuous (fun w : L2 => ∫ q, (w i q).re * (w j q).re * a q ∂haar) := by
  let A : Lp ℝ ∞ haar := a.toLp ∞ haar ℝ
  let B := (ContinuousLinearMap.mul ℝ ℝ).holderL haar ∞ 2 2 A
  have he : (fun w : L2 => ∫ q, (w i q).re * (w j q).re * a q ∂haar) =
      (fun w => inner ℝ (coord i w) (B (coord j w))) := by
    funext w
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    have hd : ∀ᵐ q ∂haar, B (coord j w) q = A q * coord j w q :=
      (ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r := 2) A (coord j w)
    have ha : ∀ᵐ q ∂haar, A q = a q := a.coeFn_toAEEqFun haar
    filter_upwards [coord_ae i w,coord_ae j w,hd,ha] with q hi hj hq hA
    rw [hq,hA,hi,hj,RCLike.inner_apply,conj_trivial]
    ring
  rw [he]
  exact (coord_continuous i).inner (𝕜 := ℝ) (B.continuous.comp (coord_continuous j))

theorem continuous_transport (φ : C(Torus,Plane)) (hφ : IsSmooth φ) :
    Continuous (fun w => transport w φ) := by
  unfold transport
  apply continuous_finsetSum
  intro i _
  apply continuous_finsetSum
  intro j _
  let f := PeriodEnergyBalance.coordinateField (WeakTest.spatial φ hφ) j
  let a : C(Torus,ℝ) := ⟨TestTransport.coord f i,TestTransport.coord_continuous f i⟩
  have he : (fun q => component (fderiv ℝ (lift φ) (representative q) (direction j)) i)
      = (a : Torus → ℝ) := by
    funext q
    exact (TestTransport.coord_rep f i q).symm
  simpa only [← he] using weighted_continuous i j a

/-- Passage to the limit in the force paired with a fixed test field,
using the Bochner space on the shorter interval. -/
theorem pairing_integral_limit
    (hf : ∀ n, MemLp (hₙ n) 2 (volume.restrict (Icc 0 T)))
    (hf' : MemLp h 2 (volume.restrict (Icc 0 T)))
    (hh : Tendsto (fun n => ∫ s in Icc 0 T, ‖hₙ n s - h s‖ ^ 2) atTop (𝓝 0))
    (b : L2) {t : ℝ} (ht : t ∈ Icc 0 T) :
    Tendsto (fun n => ∫ s in (0:ℝ)..t, pairing (hₙ n s) b) atTop
      (𝓝 (∫ s in (0:ℝ)..t, pairing (h s) b)) := by
  have hb : MemLp (fun _ : ℝ => b) 2 (volume.restrict (Icc 0 t)) := memLp_const _
  have hlim := EnergyLimit.tendsto_toLp hf hf' hh ht.2
  have he {f : ℝ → L2} (hi : MemLp f 2 (volume.restrict (Icc 0 t))) :
      (∫ s in (0:ℝ)..t, pairing (f s) b) =
        (inner ℂ (hi.toLp f) (hb.toLp (fun _ => b))).re := by
    rw [intervalIntegral.integral_of_le ht.1, ← integral_Icc_eq_integral_Ioc]
    exact EnergyLimit.power_eq hi hb
  have hsub := Measure.restrict_mono_set volume
    (show Icc 0 t ⊆ Icc 0 T from Icc_subset_Icc_right ht.2)
  rw [he (hf'.mono_measure hsub)]
  apply ((Complex.continuous_re.tendsto _).comp (hlim.inner (𝕜 := ℂ) tendsto_const_nhds)).congr'
  exact Eventually.of_forall fun n => (he ((hf n).mono_measure hsub)).symm

theorem state_integral_limit
    (hcₙ : ∀ n, ContinuousOn (uₙ n) (Icc 0 T))
    (hc : ContinuousOn u (Icc 0 T)) (hu : TendstoUniformlyOn uₙ u atTop (Icc 0 T))
    {A : L2 → ℝ} (hA : Continuous A) {t : ℝ} (ht : t ∈ Icc 0 T) :
    Tendsto (fun n => ∫ s in (0:ℝ)..t, A (uₙ n s)) atTop
      (𝓝 (∫ s in (0:ℝ)..t, A (u s))) := by
  let X := Icc (0:ℝ) T
  let U : ℕ → C(X,L2) := fun n => ⟨_,(hcₙ n).domRestrict⟩
  let V : C(X,L2) := ⟨_,hc.domRestrict⟩
  let Q : C(X,L2) → C(X,ℝ) := fun W => ⟨fun s => A (W s),hA.comp W.continuous⟩
  have hQ : Continuous Q :=
    ContinuousMap.continuous_of_continuous_uncurry Q (hA.comp continuous_eval)
  have hUV : Tendsto U atTop (𝓝 V) :=
    ContinuousMap.tendsto_iff_tendstoUniformly.mpr
      (tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.mp hu)
  have hconv : TendstoUniformlyOn (fun n s => A (uₙ n s)) (fun s => A (u s))
      atTop (Icc 0 T) :=
    tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.mpr
      (ContinuousMap.tendsto_iff_tendstoUniformly.mp ((hQ.tendsto _).comp hUV))
  have hsub : uIcc 0 t ⊆ Icc 0 T := by rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2
  exact (hconv.mono hsub).tendsto_intervalIntegral_of_continuousOn
    (Eventually.of_forall fun n => hA.comp_continuousOn ((hcₙ n).mono hsub))

/-- Strong convergence in C([0,T],L²) of the velocities and in
L²([0,T],L²) of the total forces preserves every tested equation. -/
theorem momentum (hT : 0 < T) (hsol : ∀ n, Registry.Momentum ν T (uₙ n) (hₙ n))
    (hcₙ : ∀ n, ContinuousOn (uₙ n) (Icc 0 T))
    (hc : ContinuousOn u (Icc 0 T)) (hu : TendstoUniformlyOn uₙ u atTop (Icc 0 T))
    (hf : ∀ n, MemLp (hₙ n) 2 (volume.restrict (Icc 0 T)))
    (hf' : MemLp h 2 (volume.restrict (Icc 0 T)))
    (hh : Tendsto (fun n => ∫ s in Icc 0 T, ‖hₙ n s - h s‖ ^ 2) atTop (𝓝 0)) :
    Registry.Momentum ν T u h := by
  intro φ hφ hd
  let A := fun w => -(ν * diffusion w φ) + transport w φ
  let b := toL2 φ
  have hA : Continuous A := (continuous_const.mul (continuous_diffusion φ hφ)).neg.add
    (continuous_transport φ hφ)
  have he (w y : L2) : testedRHS ν w y φ = pairing y b + A w := by
    unfold testedRHS A b
    rw [sub_eq_add_neg,add_assoc]
  have hi {f : ℝ → L2} (hfi : MemLp f 2 (volume.restrict (Icc 0 T))) :
      IntegrableOn (fun s => pairing (f s) b) (Icc 0 T) :=
    EnergyLimit.power_integrable hfi (memLp_const b)
  have hj {w : ℝ → L2} (hw : ContinuousOn w (Icc 0 T)) :
      IntegrableOn (fun s => A (w s)) (Icc 0 T) := (hA.comp_continuousOn hw).integrableOn_Icc
  constructor
  · simp only [he]
    exact (hi hf').add (hj hc)
  intro t ht
  have heq {w f : ℝ → L2} (hw : ContinuousOn w (Icc 0 T))
      (hfi : MemLp f 2 (volume.restrict (Icc 0 T))) :
      (∫ s in (0:ℝ)..t, testedRHS ν (w s) (f s) φ) =
        (∫ s in (0:ℝ)..t, pairing (f s) b) + ∫ s in (0:ℝ)..t, A (w s) := by
    simp only [he]
    exact intervalIntegral.integral_add
      ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        ((hi hfi).mono_set (Icc_subset_Icc_right ht.2)))
      ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        ((hj hw).mono_set (Icc_subset_Icc_right ht.2)))
  have hp (a : ℝ) (ha : a ∈ Icc 0 T) :
      Tendsto (fun n => pairing (uₙ n a) b) atTop (𝓝 (pairing (u a) b)) := by
    simpa only [Function.comp_def,Momentum.observation_apply] using
      (((Momentum.observation b).continuous.tendsto _).comp (hu.tendsto_at ha))
  rw [heq hc hf']
  have hlim := (hp 0 ⟨le_rfl,hT.le⟩).add
    ((pairing_integral_limit hf hf' hh b ht).add (state_integral_limit hcₙ hc hu hA ht))
  apply tendsto_nhds_unique (hp t ht)
  apply hlim.congr'
  filter_upwards with n
  rw [← heq (hcₙ n) (hf n)]
  exact ((hsol n φ hφ hd).2 t ht).symm

end ControlFoundations.WeakLimit
