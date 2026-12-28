module
public import SingleControl.MeshCompact

/-! # Strong effective endpoint map at a silent instant -/
@[expose] public noncomputable section
namespace SingleControl.Mesh
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open Planar.ArcControl SingleControl.Reset SingleControl.JointWall
open SingleControl.Cone.Rough SingleControl.Wall
open scoped Topology ContDiff
set_option maxHeartbeats 600000
variable {Ω Γ : Set Plane} {dom : Domain Ω Γ} {c : Arcs Ω Γ} {p : Densities c}
  {Y : H Ω} {φ α β : ℝ → ℝ} {T a b d s e w η ε : ℝ}
  {K L : Type} [TopologicalSpace K] [TopologicalSpace L]
  {X : C(K,Solenoidal Ω)} {F : C(K,Drive Ω T)} {x : Solenoidal Ω} {q z : Scalar Ω}
  {A B : L → ℝ → ℝ} {G D : C(L,Signals c T)} {I J : Set ℝ}
  {f : Drive Ω T} {g : Signals c T} {Q : Scalar Ω →L[ℝ] Scalar Ω}
  {n : ℕ} {τ : Fin n → ℝ} {ts : List ℝ}

open SingleControl.Cone.Passive
theorem Slot.idle (h : Slot p φ I A G D) (hT : 0 < T) :
    ∃ b ∈ Ico 0 T, ∀ y, Idle b (A y) ((G+D) y) := by
  have hi := h.bg.inner
  rw [sub_self] at hi
  obtain ⟨r,b,hr,hr',hb,hs⟩ := compact_window hT h.bg.compact hi
  have hb' := (hr.trans hr').le
  refine ⟨b,⟨hb',hb⟩,?_⟩
  intro y
  have hm := Icc_subset_Icc_left (b := T) hb'
  have ho (t) (ht : b ≤ t) : t ∉ I := fun h => ht.not_gt (hs h).2
  have hh := idle_trace hb' (h.trace y) (fun t ht => Function.notMem_support.mp
    fun hn => ho t ht (h.bg.common y (subset_tsupport _ hn)))
  filter_upwards [hh,ae_restrict_mem measurableSet_Icc,
    ae_restrict_of_ae_restrict_of_subset hm (h.off y),
    ae_restrict_of_ae_restrict_of_subset hm (Lp.coeFn_add (G y) (D y))]
    with t ht ht' hu hv
  refine ⟨ht.1,?_⟩
  rw [ContinuousMap.add_apply,hv,Pi.add_apply,ht.2,hu (ho t ht'.1),add_zero]

theorem Slot.response_map [CompactSpace L] (h : Slot p φ I A G D)
    (dom : Domain Ω Γ) (hY : ProfileLift p Y) (hT : 0 < T) :
    ∃ R : C(Data Ω T,C(L,Scalar Ω)), ∀ x y,
      Reads dom Y x.1 x.2 (A y) ((G+D) y) (R x y) := by
  have ha : Continuous (fun i : L × ℝ => A i.1 i.2) := by
    simpa only [iteratedDeriv_zero] using h.bg.joint 0
  refine map_of_compacts (R := fun (x : Data Ω T) (z : C(L,Scalar Ω)) =>
    ∀ y, Reads dom Y x.1 x.2 (A y) ((G+D) y) (z y)) ?_ ?_
  · intro x u v hu hv
    exact ContinuousMap.ext fun y => (hu y).unique (hv y) hY (h.bg.valid y).smooth.continuous hT.le
  intro S hc
  let inst : CompactSpace S := isCompact_iff_compactSpace.mp hc
  obtain ⟨b,hb,hb'⟩ := h.idle hT
  obtain ⟨Z,hZ⟩ := response (A := fun i : S × L => A i.2) dom hY
    (ha.comp (continuous_fst.snd.prodMk continuous_snd))
    ⟨fun i => i.1.val.1,continuous_fst.subtype_val.fst⟩
    ⟨fun i => i.1.val.2,continuous_fst.subtype_val.snd⟩
    ⟨fun i => (G+D) i.2,(G+D).continuous.comp continuous_snd⟩ hb.1 hb.2 (fun i => hb' i.2)
  exact ⟨Z.curry,fun x y => hZ (x,y)⟩

end SingleControl.Mesh
