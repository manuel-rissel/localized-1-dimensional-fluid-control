module
public import SingleControl.EnergyTorusSmoothing
public import Planar.ContinuousControls.Model

/-!
# Uniform translations with physical energy error

The length of the free interval can depend on the desired error.
Its endpoint map then fixes the required energy tolerance.
-/
@[expose] public noncomputable section
namespace SingleControl.Energy.Torus
open Set Filter MeasureTheory FlowAnalysis ControlFoundations ControlFoundations.Registry
open Planar.Periodic
open ControlFoundations.ForcedEvolution (phase solution_restrict)
open ControlFoundations.ForcedReach (FreeEndpoint)
open ControlFoundations.PhysicalObservations (realization realization_realize representativeField
  toL2_representativeField strong)
open ControlFoundations.TerminalSmoothing (FreeFamily EnergyShift realization_injective)
open Planar.ContinuousControls (reaches_free evolution)
open scoped Topology
attribute [local irreducible] TorusSobolev.HasOrder
set_option maxHeartbeats 1200000
variable {ν a b T : ℝ} {f : ℝ → L2} {K : Type} [TopologicalSpace K] [CompactSpace K]
  {ι : Type} [Fintype ι] {G : ι → C(Torus,Registry.Plane)}

theorem shifted (hf : MemL2Hs 0 T f)
    (hr : ∀ᵐ t ∂volume.restrict (Icc 0 T), IsReal (f t))
    (ha : 0 ≤ a) (hb : b ≤ T) :
    MemL2Hs 0 (b-a) (fun t => f (a+t)) ∧
    ∀ᵐ t ∂volume.restrict (Icc 0 (b-a)), IsReal (f (a+t)) := by
  have hend : a + (b-a) ≤ T := by rwa [add_sub_cancel]
  have hμ := Measure.restrict_mono_set (volume : Measure ℝ)
    (show Icc a (a+(b-a)) ⊆ Icc 0 T from Icc_subset_Icc ha hend)
  exact ⟨ForceCost.shift_mem hf ha hend,
    (ForceCost.translate a (b-a)).quasiMeasurePreserving.ae (hr.filter_mono (ae_mono hμ))⟩

theorem free_short (hν : 0 < ν) (hf : MemL2Hs 0 T f)
    (hr : ∀ᵐ t ∂volume.restrict (Icc 0 T), IsReal (f t))
    (Z : C(K,phase 1)) (ε : ℝ) (hε : 0 < ε) :
    ∃ d > 0, ∀ a b, 0 ≤ a → b ≤ T → a < b → b-a < d →
      ∀ X, dist X Z < d → ∃ Y, FreeFamily ν f a b X Y ∧ dist Y Z < ε := by
  obtain ⟨d,hd,hclose⟩ := ForcedPulse.idle (m := 1) le_rfl hν (order_one_approx hf hr)
    (OrderOne.free_endpoint hν hf hr) (fun _ => 0) (fun _ => PhysicalPhaseSpace.solenoidalFields.zero_mem) Z ε hε
  refine ⟨d,hd,?_⟩
  intro a b ha hb hab hlen X hX
  obtain ⟨Y,hY,herr⟩ := hclose a b ha hb hab hlen X hX
  refine ⟨Y,?_,herr⟩
  intro p
  obtain ⟨c,_,u,hu,he⟩ := hY.2 p
  have hzero : toL2 (representativeField 0) = 0 := by
    rw [toL2_representativeField,← realization_realize 0 0,map_zero,map_zero]
  have hz : totalForce (fun s => f (a+s)) (fun _ => representativeField 0) c =
      (fun s => f (a+s)) := by
    funext t
    simp only [totalForce,forcing,hzero,smul_zero,Finset.sum_const_zero,add_zero]
  rw [hz] at hu
  exact ⟨u,hu,he⟩

theorem fixed_gap (hν : 0 < ν) (hf : MemL2Hs 0 T f)
    (hr : ∀ᵐ t ∂volume.restrict (Icc 0 T), IsReal (f t))
    (ha : 0 ≤ a) (hb : b ≤ T) (hab : a < b) {X Y : C(K,phase 1)}
    (hfree : FreeFamily ν f a b X Y) (ε : ℝ) (hε : 0 < ε) :
    ∃ ρ > 0, ∀ U : C(K,phase 1),
      (∀ p, dist (realization 1 (U p).val) (realization 1 (X p).val) < ρ) →
      ∃ Z, FreeFamily ν f a b U Z ∧ dist Z Y < ε := by
  let m := 1
  have hd := sub_pos.mpr hab
  obtain ⟨hf',hr'⟩ := shifted hf hr ha hb
  obtain ⟨S,hS⟩ := continuous_endpoint hν hd hf' hr'
  have hvel (x : phase m) : Velocity (realization m x.val) := by
    obtain ⟨F,hF⟩ := OrderOne.free_endpoint hν hf hr a b ha hb hab
    obtain ⟨u,hu,_⟩ := hF x
    exact hu.initial ▸ hu.solenoidal 0 ⟨le_rfl,hd.le⟩
  let J : C(phase m,{x : L2 // Velocity x}) :=
    ⟨fun x => ⟨realization m x.val,hvel x⟩,
      ((realization m).continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hY : S.comp (J.comp X) = Y := by
    ext1 p
    apply Subtype.ext
    apply realization_injective m
    obtain ⟨u,hu,he⟩ := hS (J (X p))
    obtain ⟨v,hv,hve⟩ := hfree p
    exact he.trans ((order_one_unique hν hd hf' hr' hu hv
      (right_mem_Icc.mpr hd.le)).trans hve)
  have hc : Continuous (fun V : C(K,{x : L2 // Velocity x}) => S.comp V) :=
    ContinuousMap.continuous_postcomp S
  obtain ⟨ρ,hρ,hclose⟩ := Metric.continuousAt_iff.mp
    (hc.continuousAt (x := J.comp X)) ε hε
  refine ⟨ρ,hρ,?_⟩
  intro U hU
  refine ⟨S.comp (J.comp U),?_,?_⟩
  · intro p
    obtain ⟨u,hu,he⟩ := hS (J (U p))
    exact ⟨u,hu,he.symm⟩
  · rw [← hY]
    exact hclose ((ContinuousMap.dist_lt_iff hρ).mpr hU)


/-- A jump can be placed at the end of each incoming free segment.
The duration of this jump is chosen after the required energy tolerance. -/
theorem insert (hν : 0 < ν) (hf : MemL2Hs 0 T f)
    (hr : ∀ᵐ t ∂volume.restrict (Icc 0 T), IsReal (f t)) (he : FreeEndpoint 1 ν T f)
    (ha : 0 ≤ a) (hb : b ≤ T) (hab : a < b) {X Y Z : C(K,phase 1)}
    (hfree : FreeFamily ν f a b X Y) (hp : EnergyShift (evolution K G 1 ν T f he) Y Z)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ U, (evolution K G 1 ν T f he).reaches a b X U ∧
      ∀ p, dist (realization 1 (U p).val) (realization 1 (Z p).val) < ε := by
  have hd := sub_pos.mpr hab
  obtain ⟨hf',hr'⟩ := shifted hf hr ha hb
  obtain ⟨E,hE⟩ := OrderOne.physical_flow hν hd hf' hr'
  let t : Icc (0:ℝ) (b-a) := ⟨b-a,hd.le,le_rfl⟩
  let W : Icc (0:ℝ) (b-a) → C(K,phase 1) :=
    fun t => ⟨fun p => E (X p) t,(E.continuous.comp X.continuous).eval continuous_const⟩
  have hw : Continuous W := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact (E.continuous.comp (X.continuous.comp continuous_snd)).eval continuous_fst
  have heq : W t = Y := by
    ext1 p
    apply Subtype.ext
    apply realization_injective 1
    obtain ⟨u,hu,hu'⟩ := hE (X p)
    obtain ⟨v,hv,hve⟩ := hfree p
    exact (hu' t).symm.trans ((order_one_unique hν hd hf' hr' hu hv t.property).trans hve)
  obtain ⟨δ,hδ,hpulse⟩ := hp ε hε
  obtain ⟨η,hη,hclose⟩ := Metric.continuousAt_iff.mp (hw.continuousAt (x := t)) δ hδ
  obtain ⟨d,hd',hd''⟩ := exists_between (lt_min hd (lt_min hη hδ))
  rw [lt_min_iff,lt_min_iff] at hd''
  have h₁ : a < b-d := by linarith
  have h₂ : b-d < b := sub_lt_self _ hd'
  let t' : Icc (0:ℝ) (b-a) := ⟨b-d-a,sub_nonneg.mpr h₁.le,by linarith⟩
  have hnear : dist (W t') Y < δ := by
    rw [← heq]
    apply hclose
    rw [Subtype.dist_eq,Real.dist_eq,show t'.val - t.val = -d by dsimp [t,t']; ring,
      abs_neg,abs_of_pos hd']
    exact hd''.2.1
  obtain ⟨U,hu,hU⟩ := hpulse (b-d) b (ha.trans h₁.le) hb h₂ (by linarith) (W t') hnear
  refine ⟨U,(evolution K G 1 ν T f he).concatenate (b := b-d) ?_ hu,hU⟩
  refine reaches_free he h₁.le (fun p => ?_)
  obtain ⟨u,hu,hu'⟩ := hE (X p)
  exact ⟨u,solution_restrict hu t'.property.2,hu' t'⟩

theorem coast (hν : 0 < ν) (hf : MemL2Hs 0 T f)
    (hr : ∀ᵐ t ∂volume.restrict (Icc 0 T), IsReal (f t)) (he : FreeEndpoint 1 ν T f)
    (W : C(K,phase 1))
    (hw : ∀ U, EnergyShift (evolution K G 1 ν T f he) U (U+W)) (X : C(K,phase 1)) :
    (evolution K G 1 ν T f he).Relates X (X+W) := by
  intro ε hε
  obtain ⟨ρ,hρ,hfinal⟩ := free_short hν hf hr (X+W) _ (half_pos hε)
  obtain ⟨d,hd,hfirst⟩ := free_short hν hf hr X ρ hρ
  refine ⟨min d ρ,lt_min hd hρ,?_⟩
  intro a b ha hb hab hlen X' hX'
  let c := (a+b)/2
  have hac : a < c := by unfold c; linarith
  have hcb : c < b := by unfold c; linarith
  obtain ⟨Z,hZ,hZX⟩ := hfirst a c ha (hcb.le.trans hb) hac
    (by linarith [(lt_min_iff.mp hlen).1]) X' (lt_min_iff.mp hX').1
  have hc := ha.trans hac.le
  obtain ⟨Y,hY,hnear⟩ := hfinal c b hc hb hcb (by linarith [(lt_min_iff.mp hlen).2])
    (Z+W) (by rwa [dist_add_right])
  obtain ⟨δ,hδ,hgap⟩ := fixed_gap hν hf hr hc hb hcb hY _ (half_pos hε)
  obtain ⟨U,hU,herr⟩ := insert hν hf hr he ha (hcb.le.trans hb) hac hZ (hw Z) δ hδ
  obtain ⟨V,hV,hVY⟩ := hgap U herr
  refine ⟨V,(evolution K G 1 ν T f he).concatenate hU ?_,(dist_triangle V Y _).trans_lt
    ((add_lt_add hVY hnear).trans_eq (add_halves ε))⟩
  exact reaches_free he hcb.le hV

end SingleControl.Energy.Torus
