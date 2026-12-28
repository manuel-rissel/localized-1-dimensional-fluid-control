module

public import SingleControl.Wall
public import Boundary.ScheduledStart
public import Boundary.ControlledEvolution
public import Boundary.WeakLifts
public import Boundary.UnconditionalLifts

/-! # Evolution for a single prescribed wall profile

Solve the equation after a free interval. The analytic solver uses one
fixed zero channel and one scaled copy of the given signal. The output
is a motion with the two physical Green identities in the original chart.
-/
@[expose] public noncomputable section
namespace SingleControl.Wall
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar.ArcControl Planar.InletProof SingleControl.Inlet
open scoped Topology ContDiff InnerProductSpace

variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} (p : Densities c)
  {φ : ℝ → ℝ} (h : Trace c φ) (hne : ∃ z, φ z ≠ 0)
  {d : Chart Ω (frontier Ω)} (hd : c.Aligned d)
  {ν T b : ℝ} {F : ℝ → H Ω} {α : ℝ → ℝ} {x : H Ω}
set_option maxHeartbeats 1700000

def scale (α : ℝ → ℝ) (t : ℝ) := 2/3 * α t

include hd in
theorem recover {y : X Ω}
    (hr : @Endpoint (pair p h hne) Ω (frontier Ω) d ν T x F (fun _ => 0) (scale α) (val Ω y)) :
    Ends p φ ν T x F α y := by
  let pa : GatePair := pair p h hne
  obtain ⟨s,hi,he⟩ := hr
  refine ⟨⟨s.U,s.u,s.ω,s.Dω,s.continuous,s.energy,s.value,s.curl,s.curl_continuous,
    s.curl_energy,s.momentum,?_,?_⟩,hi,he⟩
  · intro t ht ψ hψ hk
    refine (s.normal t ht ψ hψ hk).trans (Eq.trans ?_
      ((p.normal_integral hd (α t) 0 hψ.continuous).trans ?_))
    · apply setIntegral_congr_fun measurableSet_Ioo
      intro z _
      simp only [zero_smul,zero_add,add_zero,Prod.smul_fst,smul_eq_mul]
      change ψ (d.ξ z) * (2/3 * α t * (3/2 * (@GatePair.g p.gates z - @GatePair.f p.gates z))) =
        ψ (d.ξ z) * (α t * (@GatePair.g p.gates z - @GatePair.f p.gates z))
      ring
    · simp [Planar.Wall.q₀]
  · filter_upwards [s.vorticity] with t ht
    intro i ψ hψ hk
    have hn : ContDiff ℝ ∞ (fun z => c.n z i) :=
      (PiLp.proj 2 (fun _ : Fin 2 => ℝ) i : Vec →L[ℝ] ℝ).contDiff.comp c.regular
    have he' := (on_arcs h).scale (α t)
    refine (ht i ψ hψ hk).trans (Eq.trans ?_ (he'.weighted (fun z => ψ (c.ξ z) * c.n z i)
      (fun z => ψ (d.ξ z) * d.n z i) ((hψ.comp c.smooth).mul hn) ?_ ?_))
    · apply setIntegral_congr_fun measurableSet_Ioo
      intro z _
      change _ * (scale α t * pull c ((3/2:ℝ) • φ) z) = _
      simp only [map_smul,Pi.smul_apply,scale,smul_eq_mul]
      ring
    · intro z hz
      rw [hd.inlet z (Ioo_subset_Icc_self hz),hd.normal z (Ioo_subset_Icc_self hz)]
    · intro z hz
      right
      have ho : c.outletPos z ∉ Ioo 0 c.L :=
        fun hm => by linarith [hm.2,(c.outlet_iff.mpr hz).1,c.gap]
      simp [h.off _ ho]

include h hne in
/-- Endpoint families for the actual one-profile equation, without a saturation
hypothesis. The compact parameter only has to control the signal and its slope. -/
theorem continuous_endpoints {K : Type} [TopologicalSpace K] [CompactSpace K]
    (dom : Domain Ω Γ) (hν : 0 < ν) (hb : 0 < b) (hbt : b < T)
    (hx : x ∈ Solenoidal Ω) (hf : MemLp F 2 (volume.restrict (Icc 0 T)))
    (a : K → ℝ → ℝ) (ha : ∀ k, ContDiff ℝ ∞ (a k))
    (hs : ∀ k, tsupport (a k) ⊆ Icc b T)
    (hv : Continuous (fun z : K × ℝ => a z.1 z.2))
    (hdv : Continuous (fun z : K × ℝ => deriv (a z.1) z.2)) :
    ∃ U : C(K,X Ω), ∀ k, Ends p φ ν T x F (a k) (U k) := by
  let pa : GatePair := pair p h hne
  obtain ⟨d,hd⟩ := c.aligned_chart dom
  have hΩ := whole_wall dom
  obtain ⟨w⟩ := hΩ.harmonic_lifts hΩ.dirichlet_solver hd.oriented hd.embedded
  obtain ⟨l⟩ := w.trace_lifts hΩ hd.oriented
  have hT := hb.trans hbt
  obtain ⟨u,hu⟩ := hΩ.free_prefix d hν hT x hx F hf
  let β := fun k => scale (a k)
  have hβ (k : K) : ContDiff ℝ ∞ (β k) := contDiff_const.mul (ha k)
  have hβs (k : K) : tsupport (β k) ⊆ Icc b T := by
    apply closure_minimal _ isClosed_Icc
    intro t ht
    exact hs k (subset_tsupport (a k) (show a k t ≠ 0 from
      fun hz => ht (by simp [β,scale,hz])))
  have hβv : Continuous (fun z : K × ℝ => β z.1 z.2) := continuous_const.mul hv
  have hβd : Continuous (fun z : K × ℝ => deriv (β z.1) z.2) := by
    refine (continuous_const.mul hdv : Continuous (fun z : K × ℝ => (2/3:ℝ) *
      deriv (a z.1) z.2)).congr ?_
    intro z
    exact (((ha z.1).differentiable (by simp) z.2).hasDerivAt.const_mul (2/3:ℝ)).deriv.symm
  have hD := sub_pos.mpr hbt
  have hF := Free.shift_force hf hD.le (sub_le_self T hb.le)
  rw [sub_sub_cancel] at hF
  obtain ⟨z,hz,he⟩ := l.evolution hν hD (u b) F hF (fun _ => 0) β
    contDiff_const hβ hβv hβd
  let t : Icc (0:ℝ) (T-b) := ⟨T-b,right_mem_Icc.mpr hD.le⟩
  let U : C(K,X Ω) := ⟨fun k => reconstruction w.mean.dom.curl_bijective (z k t),
    (reconstruction w.mean.dom.curl_bijective).continuous.comp (hz.eval continuous_const)⟩
  refine ⟨U,fun k => ?_⟩
  specialize he k
  rw [add_sub_cancel] at he
  obtain ⟨s,_,hsz⟩ := he
  have hlast : s.z T = z k t := by
    have eq := hsz t
    change s.z (b + (T-b)) = z k t at eq
    rwa [add_sub_cancel] at eq
  have hzero : tsupport (fun _ : ℝ => (0:ℝ)) ⊆ Icc b T := by simp
  obtain ⟨r,hr⟩ := s.active continuous_const (hβ k).continuous hzero (hβs k)
  have hend := r.join (hu.2 b ⟨hb,hbt.le⟩) dom.isOpen hb hbt hf
    (fun _ _ => rfl) (zero_before (hβ k).continuous (hβs k))
  rw [hr,hlast] at hend
  exact recover p h hne hd hend

end SingleControl.Wall
