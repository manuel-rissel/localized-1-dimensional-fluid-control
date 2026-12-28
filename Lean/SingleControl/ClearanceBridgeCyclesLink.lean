module
public import SingleControl.ClearanceBridgeCyclesSchedule

/-! # Concatenations and limits that preserve the reversal structure -/

@[expose] public noncomputable section
namespace SingleControl.ClearanceBridge.Playback
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff Topology InnerProductSpace

open SingleControl.Reversal
open SingleControl.Reversal SingleControl.JointWall SingleControl.Bracket
open SingleControl.Cone.Rough SingleControl.Reset Planar.ArcControl
open scoped Topology ContDiff

variable {Ω Γ E C D K : Set Plane} {c : Arcs Ω Γ} {p : Densities c}
  {dom : Domain Ω Γ} {Y : H Ω} {ψ χ : Plane → ℝ} {s : Switched.Stream}
  {r t ε δ a : ℝ}


variable {φ : ℝ → ℝ} {l u v : Cut.Passage Ω}


/-- The passage l is the observation still to come. The passage
v acts on the initial datum and includes the added backward transport. -/
def Link (dom : Domain Ω Γ) (c : Arcs Ω Γ) (Y : H Ω) (φ : ℝ → ℝ)
    (l v : Cut.Passage Ω) :=
  Prefix dom c Y φ (l.operator dom.isOpen) (v.operator dom.isOpen)

theorem Link.refl (dom : Domain Ω Γ) (c : Arcs Ω Γ) (Y : H Ω) (φ : ℝ → ℝ)
    (l : Cut.Passage Ω) : Link dom c Y φ l l := by
  intro T a d η ε _ hd _ hη he K _ _ _ X f
  exact ⟨0,⟨le_rfl,hd⟩,0,by rw [add_zero]; exact .idle hη a,X,fun k =>
    ⟨fun U _ hx => by rwa [add_zero],by simpa using he⟩⟩

theorem Link.comp (h : Link dom c Y φ l u) (h' : Link dom c Y φ u v) :
    Link dom c Y φ l v := by
  intro T a d η ε ha hd ht hη he K _ _ _ X f
  obtain ⟨r,hr,α,hα,Z,hZ⟩ := h' T a (d/2) η (ε/2) ha (half_pos hd)
    (by linarith only [ht,hd]) hη (half_pos he) K X f
  have har := add_pos_of_pos_of_nonneg ha hr.1
  obtain ⟨s,hs,β,hβ,V,hV⟩ := h T (a+r) (d/2) η (ε/2) har (half_pos hd)
    (by linarith only [ht,hr.2]) hη (half_pos he) K Z f
  have hab := le_add_of_nonneg_right (a := a) hr.1
  have hbt := le_add_of_nonneg_right (a := a+r) hs.1
  refine ⟨r+s,⟨add_nonneg hr.1 hs.1,by linarith only [hr.2,hs.2]⟩,
    α+β,by rw [← add_assoc]; exact hα.append hβ,V,?_⟩
  intro k
  rw [← add_assoc]
  exact ⟨(hZ k).1.append (hα.admissible ha.le) (hβ.admissible har.le) hab hbt (hV k).1,
    (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans_lt
      ((add_lt_add (hV k).2 (hZ k).2).trans_eq (add_halves ε))⟩

theorem Link.limit {p : ℕ → Cut.Passage Ω}
    (hs : ∀ n, Link dom c Y φ l (p n)) (ha : ∀ n, (p n).active = v.active)
    (hb : ∀ x ∈ v.active, Tendsto (fun n => (p n).back x) atTop (𝓝 (v.back x))) :
    Link dom c Y φ l v := by
  intro T a d η ε h₀ hd ht hη he K _ _ _ X f
  have h := Cut.Passage.uniform (p := p) (q := v) dom
    (Eventually.of_forall (fun x => ⟨Eventually.of_forall (fun n => by rw [ha n]),hb x⟩))
    (isCompact_range X.continuous) (half_pos he)
  obtain ⟨n,hn⟩ := h.exists
  obtain ⟨r,hr,α,hα,Z,hZ⟩ := hs n T a d η (ε/2) h₀ hd ht hη (half_pos he) K X f
  exact ⟨r,hr,α,hα,Z,fun k => ⟨(hZ k).1,
    (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans_lt
      ((add_lt_add (hZ k).2 (hn _ (mem_range_self k))).trans_eq (add_halves ε))⟩⟩

end SingleControl.ClearanceBridge.Playback
