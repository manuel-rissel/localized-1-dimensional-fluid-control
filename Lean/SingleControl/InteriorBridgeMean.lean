module
public import SingleControl.InteriorBridgeCriterion
public import SingleControl.EnergyMoments
public import Planar.InteriorProof.SeedLift

/-! # Finite rank of the compact streams on a saturated disk -/

@[expose] public noncomputable section
namespace SingleControl.InteriorBridge.Scales
open Set Filter Metric MeasureTheory
open LocalizedBoundary LocalizedBoundary.Spatial Planar Planar.Interior Shifts TwoDisk WallEvolution
open scoped Topology ContDiff
local notation "Field" => Plane → Plane

variable {O : Set Plane} {E : Submodule ℝ (Field)} {A : Annuli}
  {s t : Finset ℕ} {n : ℕ} {p y z : Plane} {ρ : ℝ}

variable {Ω Γ : Set Plane} {dom : Domain Ω Γ}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {j : X Ω →L[ℝ] V} {W : Submodule ℝ V}
  {U : Submodule ℝ (X Ω)} {kind : Energy.Forcing}

/-- All compact streams of integral zero lie in a locally saturated space. -/
theorem field_of_mean_zero (dom : Domain Ω Γ) (hsub : O ⊆ Ω) (hl : LocalCurls U O)
    {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ O) (hm : (∫ x, f x) = 0) : Extension.field f ∈ wall U := by
  have he : move f 0 = f := by funext x; simp [move]
  let y := vortex dom f 0
  have hi := hs.trans hsub
  have hcurl : ⇑(curl Ω y) =ᵐ[volume.restrict Ω] planarLap f := by
    simpa only [he] using vortex_curl dom 0 hf hc
  have hm' : curl Ω y ∈ patchTests Ω O := ⟨_,
    ⟨planarLap_smooth hf,hc.of_isClosed_subset (isClosed_tsupport _) (planarLap_support f),
      (planarLap_support f).trans hi,hcurl.symm⟩,(planarLap_support f).trans hs⟩
  have hpair (q : Four) : (∫ x in Ω, q.eval x * curl Ω y x) = 0 := by
    calc
      _ = ∫ x in Ω, q.eval x * planarLap f x := by
        apply integral_congr_ae
        filter_upwards [hcurl] with x hx
        rw [hx]
      _ = 0 := by rw [four_lap_on_domain q hf hc hi,hm,mul_zero]
  obtain ⟨w,hw,hw'⟩ := hl _ hm' hpair
  have hy := dom.curl_bijective.1 hw'
  refine ⟨y,hy ▸ hw,?_⟩
  simpa only [he] using vortex_ae dom (z := 0) hf hc (by rw [he]; exact hi)

private theorem field_sub_smul {f g : Plane → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (b : ℝ) : Extension.field (f-b • g) = Extension.field f - b • Extension.field g := by
  have hb : ContDiff ℝ ∞ (b • g) := contDiff_const.smul hg
  funext x
  simp [Extension.field, fderiv_sub (hf.differentiable (by simp) x)
    (hb.differentiable (by simp) x),fderiv_const_smul_field]
  ring

theorem finite_of_local (dom : Domain Ω Γ) (hc : IsClosed (W : Set V))
    (h : Energy.Local j W) : FiniteRank Ω (wall (W.comap j.toLinearMap)) := by
  obtain ⟨p,ρ,hρ,hD,hconv⟩ := h
  obtain ⟨g,⟨hg,hgc,hgs⟩,_,h1⟩ :=
    FlowAnalysis.ZeroMeanTests.exists_normalized_test (disk_open p ρ) (disk_nonempty p hρ)
  let E := wall (W.comap j.toLinearMap)
  have hsub := subset_closure.trans hD
  have hl := (lemma_6_1 dom hρ hsub (hc.preimage j.continuous)).mp hconv
  have hh : Submodule.span ℝ (E.mkQ '' Streams (disk p ρ)) ≤
      Submodule.span ℝ {E.mkQ (Extension.field g)} := by
    apply Submodule.span_le.mpr
    rintro _ ⟨_,⟨f,hf,hfc,hfs,rfl⟩,rfl⟩
    let b := ∫ x, f x
    have hb : ContDiff ℝ ∞ (b • g) := contDiff_const.smul hg
    have hbc : HasCompactSupport (b • g) := hgc.smul_left
    have hbs : tsupport (b • g) ⊆ disk p ρ :=
      (tsupport_smul_subset_right (fun _ => b) g).trans hgs
    have hz : (∫ x, (f - b • g) x) = 0 := by
      simp only [Pi.sub_apply]
      rw [integral_sub (hf.continuous.integrable_of_hasCompactSupport hfc)
        (hb.continuous.integrable_of_hasCompactSupport hbc)]
      simp [integral_const_mul,h1,b]
    have hu : Extension.field (f - b • g) ∈ E :=
      field_of_mean_zero dom hsub hl (hf.sub hb) (hfc.sub hbc)
        ((tsupport_sub _ _).trans (union_subset hfs hbs)) hz
    rw [field_sub_smul hf hg,← Submodule.ker_mkQ E,LinearMap.mem_ker,map_sub,map_smul,
      sub_eq_zero] at hu
    exact Submodule.mem_span_singleton.mpr ⟨b,hu.symm⟩
  exact ⟨p,ρ,hρ,hD,Module.Finite.of_injective
    (Submodule.inclusion hh) (Submodule.inclusion_injective hh)⟩

end SingleControl.InteriorBridge.Scales
