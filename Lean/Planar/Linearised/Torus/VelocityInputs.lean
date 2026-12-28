module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.Linearised.Torus.VelocityData
public import FlowAnalysis.PeriodControl

/-! # Smooth velocity inputs as elements of the order-one graph

For a smooth solenoidal velocity of zero physical mean, membership of
the initial datum and continuity of the source follow automatically.
-/

@[expose] public noncomputable section
namespace Planar.Linearised.Periodic

open Set MeasureTheory FlowAnalysis ControlFoundations ControlFoundations.Registry
open RealSmoothSobolev (SmoothField ofSmooth realize)
open ForceProjection (project)
open GlobalVectorCalculus (planarCurl)
attribute [local irreducible] TorusSobolev.HasOrder
set_option maxHeartbeats 500000

theorem state_of_smooth (v : C(Torus,Plane)) (hv : IsSmooth v)
    (hdiv : ∀ x, divergence (lift v) x = 0) (hmean : mean (toL2 v) = 0) :
    ∃! u : H1.State, toL2 v = H1.field u := by
  let b := WeakTest.spatial v hv
  let z := (PeriodGeometry.rescale period_pos).symm b
  have hvz : lift v = (PeriodGeometry.rescale period_pos z : Plane → Plane) :=
    congrArg Subtype.val ((PeriodGeometry.rescale period_pos).apply_symm_apply b).symm
  have hd (x : Plane) : PhysicalStress.divergence z x = 0 :=
    (PeriodControl.divergence_normalize period_pos b x).trans (hdiv _)
  have he := rescaled_class v z hvz
  have hfix : project (toL2 v) = toL2 v := by
    apply (PeriodL2.pullback period_pos).injective
    rw [ForceProjection.pullback_project, he, physical_pullback,
      RealSmoothSobolev.ofSmooth_coe, map_smul]
    have h : TorusFourier.leray (realize 1 z).val = (realize 1 z).val :=
      TorusSolenoidal.leray_ofPeriodicPlanar_of_divergence_zero z
        (RealSmoothSobolev.smooth z) (RealSmoothSobolev.periodic z) hd
    exact ((TorusFourier.leray.restrictScalars ℝ).map_smul period (realize 1 z).val).trans
      (congrArg (period • ·) h)
  have hr : IsReal (toL2 v) := by rw [he]; exact physical_real _ _
  have hm : MemHs 1 (toL2 v) := by rw [he]; exact physical_mem _ _
  obtain ⟨u,hu,_⟩ := (H1.range_iff (toL2 v)).mpr
    ⟨⟨hr,(ForceProjection.project_iff _).mp hfix⟩,hmean,hm⟩
  exact ⟨u,hu.symm,fun _ h => H1.field_injective (h.symm.trans hu.symm)⟩

private theorem curl_continuous {S : ℝ} (v : ℝ → C(Torus,Plane)) (hv : SmoothPath S v)
    (u : Time S → H1.State) (hu : ∀ t : Time S, toL2 (v t) = H1.field (u t)) :
    Continuous (fun t => H1.curl (u t)) := by
  let f := fun p : Time S × Torus => spatialCurl (v p.1) (hv.slice p.1) p.2
  have hf : Continuous f := by
    have hq : IsOpenQuotientMap (Prod.map (id : Time S → Time S) toTorus) :=
      (Homeomorph.refl _).isOpenQuotientMap.prodMap physical_quotient
    apply hq.continuous_comp_iff.mp
    have h := (Operators.curl_path hv).continuousOn.comp_continuous
      ((continuous_subtype_val.comp (continuous_fst (Y := Plane) (X := Time S))).prodMk
        continuous_snd) (fun p => ⟨p.1.property,mem_univ _⟩)
    exact h.congr fun p => (congrFun (spatialCurl_lift (v p.1) (hv.slice p.1)) p.2).symm
  let F := (⟨f,hf⟩ : C(Time S × Torus,ℝ)).curry
  apply ((ContinuousMap.toLp 2 haar ℝ (E := ℝ)).continuous.comp F.continuous).congr
  intro t
  apply Lp.ext
  refine (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) haar (F t)).trans ?_
  filter_upwards [curl_ae (v t) (hv.slice t) (hu t)] with q hq using hq.symm

theorem source_of_smooth {S : ℝ} (v : ℝ → C(Torus,Plane)) (hv : SmoothPath S v)
    (hdiv : ∀ t : Time S, ∀ x, divergence (lift (v t)) x = 0)
    (hmean : ∀ t : Time S, mean (toL2 (v t)) = 0) :
    ∃! G : C(Time S,H1.State), ∀ t : Time S, toL2 (v t) = H1.field (G t) := by
  choose u hu using (fun t : Time S =>
    (state_of_smooth (v t) (hv.slice t) (hdiv t) (hmean t)).exists)
  have hc : Continuous u := by
    apply continuous_induced_rng.mpr
    apply (H1.pair.continuous.comp (curl_continuous v hv u hu)).congr
    intro t
    exact Prod.ext (H1.field_eq (u t)).symm rfl
  refine ⟨⟨u,hc⟩,hu,fun G hG => ?_⟩
  ext1 t
  exact H1.field_injective ((hG t).symm.trans (hu t))

end Planar.Linearised.Periodic
