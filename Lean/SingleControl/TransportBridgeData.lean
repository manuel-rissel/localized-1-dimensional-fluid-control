module
public import SingleControl.Reflection
public import SingleControl.MotionUnique

/-! # Simultaneous vorticity targets and uniform removal of initial vorticity -/

@[expose] public noncomputable section
namespace SingleControl.TransportBridge
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff Topology InnerProductSpace

open Planar.ArcControl SingleControl.Cone.Rough SingleControl.JointWall SingleControl.Wall SingleControl.Reset

variable {Ω Γ : Set Plane} {ν T a b t d η ε : ℝ} {c : Arcs Ω Γ} {p : Densities c}
  {α β φ : ℝ → ℝ} {dom : Domain Ω Γ} {Y : H Ω} {K : Type} [TopologicalSpace K]

variable {D : Set (Data Ω T)} {F : ℝ → H Ω} {x : H Ω} {y : X Ω}

/-- Every representative of a force in the compact set is included. -/
def representatives (D : Set (Data Ω T)) : Set (H Ω × (ℝ → H Ω)) :=
  {r | ∃ d ∈ D, d.1.val = r.1 ∧ ⇑d.2 =ᵐ[volume.restrict (Ioo 0 T)] r.2}

theorem covered (D : Set (Data Ω T)) : Injection.Covers D (representatives D) := by
  rintro r ⟨d, hd, hx, hf⟩
  rw [restrict_Ioo_eq_restrict_Icc] at hf
  exact ⟨d, hd, hx, hf⟩

/-- A strong endpoint determines the physical vorticity at that time. -/
theorem terminal_curl (dom : Domain Ω Γ) (hT : 0 < T)
    (m : Motion p φ ν T F α) (hy : m.U T = val Ω y) : m.vort T = curl Ω y := by
  have ht := right_mem_Ioc.mpr hT
  have he : (m.u T).val = y.val := by
    apply sub_eq_zero.mp
    apply jet_zero dom.isOpen ((H1 Ω).sub_mem (m.u T).property y.property.1)
    rw [PiLp.sub_apply,m.value T ht,hy,val_apply,sub_self]
  rw [← (isCurl_iff _ _).mp (m.curl T ht),he]
  rfl

theorem terminal_unique (dom : Domain Ω Γ) (hν : 0 < ν) (hT : 0 < T)
    (hf : MemLp F 2 (volume.restrict (Ioo 0 T))) (h : Ends p φ ν T x F α y)
    (m : Motion p φ ν T F α) (hx : m.U 0 = x) : m.vort T = curl Ω y := by
  obtain ⟨n,hn,hy⟩ := h
  exact (m.unique_vort n dom hν hf (hx.trans hn.symm) (right_mem_Ioc.mpr hT)).trans
    (terminal_curl dom hT n hy)

/-- The simultaneous approximation proposition with arbitrary compact sets
of L² vorticity targets. The velocity error has a common strict margin. -/
theorem open_full (hs : Reflection.LocalSaturation dom p φ)
    (hφ : Inlet.Trace c φ) (hne : ∃ z, φ z ≠ 0)
    (hν : 0 < ν) (hb : 0 ≤ b) (ht : b < T) (hη : 0 < η) (he : 0 < ε)
    (hD : IsCompact D) {W : Set (Scalar Ω)} (hW : IsCompact W) :
    ∃ A : W → ℝ → ℝ, Family W T b η A ∧ ∃ γ < ε,
      ∀ d ∈ D, ∀ F : ℝ → H Ω, ⇑d.2 =ᵐ[volume.restrict (Ioo 0 T)] F →
        ∃ U : C(W,X Ω), ∀ w : W,
          Ends p φ ν T d.1.val F (A w) (U w) ∧
          ‖U w - reconstruction dom.curl_bijective w.val‖ ≤ γ := by
  obtain ⟨Y,hY,hl⟩ := hs.local_traces
  have hu := hl.viscosity (GeneralTrace.elementary hY hφ hne hl) hY hφ hne hν hb ht hD (covered D) hη
  let : CompactSpace W := isCompact_iff_compactSpace.mp hW
  let V : C(W,X Ω) := ⟨fun w => reconstruction dom.curl_bijective w.val,
    (reconstruction dom.curl_bijective).continuous.comp continuous_subtype_val⟩
  obtain ⟨A,hA,γ,hγ,h⟩ := hu.compact V he
  refine ⟨A,hA,γ,hγ,?_⟩
  intro d hd F hf
  obtain ⟨U,hU,hc⟩ := h (d.1.val,F) ⟨d,hd,rfl,hf⟩
  exact ⟨U,fun w => ⟨hU w,hc w⟩⟩

/-- A single mean-zero smooth control gives uniform L² removal for all
physical motions, with a common bound strictly below the tolerance. -/
theorem reset (hs : Reflection.LocalSaturation dom p φ)
    (hφ : Inlet.Trace c φ) (hne : ∃ z, φ z ≠ 0)
    (hν : 0 < ν) (hb : 0 ≤ b) (ht : b < T) (hη : 0 < η) (he : 0 < ε)
    (hD : IsCompact D) :
    ∃ α, Admissible T b η α ∧ ∃ γ < ε,
      ∀ d ∈ D, ∀ F : ℝ → H Ω, ⇑d.2 =ᵐ[volume.restrict (Ioo 0 T)] F →
      (∃ m : Motion p φ ν T F α, m.U 0 = d.1.val) ∧
      ∀ m : Motion p φ ν T F α, m.U 0 = d.1.val → ‖m.vort T‖ ≤ γ := by
  obtain ⟨δ,hδ,hc⟩ := Metric.continuousAt_iff.mp
    (show ContinuousAt (curl Ω) 0 from (curl Ω).continuous.continuousAt) _ (half_pos he)
  obtain ⟨A,hA,γ,hγ,h⟩ := open_full hs hφ hne hν hb ht hη hδ hD
    (isCompact_singleton (x := (0 : Scalar Ω)))
  let w : ({0} : Set (Scalar Ω)) := ⟨0,mem_singleton _⟩
  refine ⟨A w,hA.valid w,_,half_lt_self he,?_⟩
  intro d hd F hf
  obtain ⟨U,hU⟩ := h d hd F hf
  obtain ⟨hu,hr⟩ := hU w
  constructor
  · obtain ⟨m,hm,_⟩ := hu
    exact ⟨m,hm⟩
  intro m hm
  have hf' : MemLp F 2 (volume.restrict (Ioo 0 T)) := by
    rw [restrict_Ioo_eq_restrict_Icc] at hf ⊢
    exact (Lp.memLp d.2).ae_eq hf
  rw [terminal_unique dom hν (hb.trans_lt ht) hf' hu m hm]
  have h0 : dist (U w) 0 < δ := by
    simpa only [w,map_zero,sub_zero,dist_zero_right] using hr.trans_lt hγ
  simpa only [map_zero,dist_zero_right] using (hc h0).le

end SingleControl.TransportBridge
