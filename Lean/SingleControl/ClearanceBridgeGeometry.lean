module
public import SingleControl.ClearanceBridgeSpeed

/-! # Closed survivors, endpoint clearance and the exceptional set -/

@[expose] public noncomputable section
namespace SingleControl.ClearanceBridge
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff Topology InnerProductSpace

open Planar.ArcControl SingleControl.Cone.Rough SingleControl.JointWall SingleControl.Wall SingleControl.Reset

variable {Ω Γ : Set Plane} {ν T a b t d η ε L : ℝ} {c : Arcs Ω Γ} {p : Densities c}
  {α β φ : ℝ → ℝ} {dom : Domain Ω Γ} {Y : H Ω} {K : Type} [TopologicalSpace K]

open SingleControl.TransportBridge SingleControl.SignedRealization

variable {I : Law p} {m : Cut.OutwardLift p Y} {l v : Cut.Passage Ω}

open SingleControl.Reversal

variable {x : Plane}

/-- Both endpoint estimates transfer to every outward lift, since only
the restriction of the vector field to the closed domain is relevant. -/
theorem clearance (dom : Domain Ω Γ) (hY : ProfileLift p Y) (m : Cut.OutwardLift p Y) :
    Cut.Clears m ∧ ∃ k, Signed.EndClear m k := by
  obtain ⟨n,_,hc,k,hk,hs⟩ := Signed.cleared_cut dom hY
  refine ⟨fun L hL => (retained dom m n L (Subset.refl _)).trans (hc L hL),k,hk,?_⟩
  filter_upwards [hs] with d hd
  exact fun x hx => hd x (retained dom m n d (Subset.refl _) hx)

theorem avoids (hc : Cut.Clears m) (h : x ∈ Cut.initial m.flow (closure Ω) L)
    (ht : t ∈ Ico 0 L) : m.flow.Φ t x ∉ inlet c := by
  apply hc (L-t) (sub_pos.mpr ht.2)
  intro s hs
  rw [← m.flow.add]
  exact h _ ⟨add_nonneg hs.1 ht.1,add_le_of_le_sub_right hs.2⟩

/-- A particle starting in the interior and staying in the closed domain
has no contact before the very end of the cut. -/
theorem inside (dom : Domain Ω Γ) (hY : ProfileLift p Y) (hx : x ∈ Ω)
    (h : x ∈ Cut.initial m.flow (closure Ω) L)
    (ht : t ∈ Ico 0 L) : m.flow.Φ t x ∈ Ω := by
  obtain ⟨ρ,hρ,_,hi,hw⟩ := dom.wall_function
  let f := fun r => ρ (m.flow.Φ r x)
  have hd (r : ℝ) : HasDerivAt f (fderiv ℝ ρ (m.flow.Φ r x) (m.Z (m.flow.Φ r x))) r :=
    ((hρ.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt r (m.flow.curve x r))
  have hf : Differentiable ℝ f := fun r => (hd r).differentiableAt
  by_contra hn
  let S := Icc 0 t ∩ f ⁻¹' Ici 0
  have hc : IsCompact S := isCompact_Icc.inter_right (isClosed_Ici.preimage hf.continuous)
  have ht' : t ∈ S := ⟨right_mem_Icc.mpr ht.1,le_of_not_gt (fun hh => hn ((hi _).mpr hh))⟩
  obtain ⟨s,hs,hm⟩ := hc.exists_isMinOn ⟨t,ht'⟩ continuous_id.continuousOn
  have hs₀ : 0 ≤ f s := hs.2
  have hs' : 0 < s := hs.1.1.lt_of_ne fun he => by
    rw [← he,show f 0 = ρ x by simp [f,m.flow.identity]] at hs₀
    exact hs₀.not_gt ((hi x).mp hx)
  have hsL : s ∈ Ico 0 L := ⟨hs.1.1,hs.1.2.trans_lt ht.2⟩
  have hwall : m.flow.Φ s x ∈ frontier Ω :=
    ⟨h s (Ico_subset_Icc_self hsL),fun h => hs₀.not_gt ((hi _).mp (interior_subset h))⟩
  obtain ⟨A,hA⟩ := speed dom hY m hρ hi hw hwall (avoids (clearance dom hY m).1 h hsL)
  have hneg (r : ℝ) (hr : r ∈ Ico 0 s) : f r < 0 := by
    by_contra! hnr
    have hs' : r ∈ S := ⟨⟨hr.1,hr.2.le.trans hs.1.2⟩,hnr⟩
    exact hr.2.not_ge (hm hs')
  apply hs₀.not_gt
  apply no_contact (A := A) hs' hf hneg
  filter_upwards [(m.flow.curve x s).continuousAt.tendsto.eventually hA] with r hr
  intro hr'
  rw [(hd r).deriv]
  exact hr ((hi _).mpr hr')

theorem exceptional (dom : Domain Ω Γ) (hY : ProfileLift p Y)
    (m : Cut.OutwardLift p Y) (hL : 0 < L) :
    Cut.initial m.flow (closure Ω) L \ Cut.initial m.flow Ω L ⊆
      frontier Ω ∪ m.flow.Φ L ⁻¹' frontier Ω := by
  rintro x ⟨hx,hn⟩
  by_cases hi : x ∈ Ω
  · right
    refine ⟨hx L (right_mem_Icc.mpr hL.le),?_⟩
    intro h
    apply hn
    intro t ht
    rcases ht.2.eq_or_lt with he | he
    · subst t
      exact interior_subset h
    exact inside dom hY hi hx ⟨ht.1,he⟩
  left
  exact ⟨Cut.initial_sub m.flow hL.le hx,fun h => hi (interior_subset h)⟩

theorem exceptional_null (dom : Domain Ω Γ) (hY : ProfileLift p Y)
    (m : Cut.OutwardLift p Y) (hL : 0 < L) :
    volume (Cut.initial m.flow (closure Ω) L \ Cut.initial m.flow Ω L) = 0 := by
  have h : ∀ᵐ x ∂(volume : Measure Plane), x ∉ frontier Ω :=
    (m.flow.transverse_ae dom).mono (fun _ hx => hx.1)
  refine measure_mono_null (exceptional dom hY m hL) ?_
  have h' := (m.flow.area L).quasiMeasurePreserving.ae h
  rw [ae_iff] at h h'
  simp only [not_not,Set.ofPred_mem_eq] at h h'
  exact measure_union_null h h'

end SingleControl.ClearanceBridge
