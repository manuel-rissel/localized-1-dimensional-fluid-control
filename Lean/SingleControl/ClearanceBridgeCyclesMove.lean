module
public import SingleControl.ClearanceBridgeCyclesFlow

/-! # Subdivision of a cleared leg retaining its balanced prefix -/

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
  {r t ε δ a : ℝ} {φ : ℝ → ℝ} {l u v : Cut.Passage Ω}

open SingleControl.SignedRealization (Law)
variable {I : Law p}

open SingleControl.Signed (extend_clear continuous_moves inlet_closed disjoint positive_source)
open Metric
variable {w b : Plane → Plane}

structure Move (dom : Domain Ω Γ) (p : Densities c) (Y : H Ω) (I : Law p)
    (C : Set Plane) (w : Plane → Plane) : Prop where
  cont : Continuous w
  area : MeasurePreserving w volume volume
  stays : MapsTo w (C ∩ Ω) Ω
  links : ∀ l v : Cut.Passage Ω, MapsTo l.back l.active C → v.active = l.active →
    EqOn v.back (w ∘ l.back) l.active → Link dom c Y I.φ l v

def Move.passage (h : Move dom p Y I C w) (l : Cut.Passage Ω)
    (hm : MapsTo l.back l.active C) : Cut.Passage Ω where
  active := l.active
  back := w ∘ l.back
  meas := l.meas
  area := h.area.comp l.area
  stays := fun _ hx => h.stays ⟨hm hx,l.stays hx⟩

theorem Move.comp (h : Move dom p Y I C w) (h' : Move dom p Y I (w '' C) b) :
    Move dom p Y I C (b ∘ w) := by
  refine ⟨h'.cont.comp h.cont,h'.area.comp h.area,?_,?_⟩
  · intro x hx
    exact h'.stays ⟨mem_image_of_mem _ hx.1,h.stays hx⟩
  intro l v hm ha hb
  let u := h.passage l hm
  exact (h.links l u hm rfl (fun _ _ => rfl)).comp
    (h'.links u v (fun _ hx => mem_image_of_mem _ (hm hx)) ha hb)

theorem identity (dom : Domain Ω Γ) (p : Densities c) (Y : H Ω) (I : Law p) (C : Set Plane) :
    Move dom p Y I C id := by
  refine ⟨continuous_id,MeasurePreserving.id _,fun _ hx => hx.2,?_⟩
  intro l v hm ha hb
  apply Link.limit (fun _ => Link.refl dom c Y I.φ l) (fun _ => ha.symm)
  intro x hx
  rw [ha] at hx
  rw [hb hx]
  exact tendsto_const_nhds

theorem subdivide (g : Extension.Flow K ψ)
    (step : ∀ D : Set Plane, IsCompact D → D ⊆ closure Ω → ∀ d : ℝ, 0 ≤ d →
      (∀ x ∈ D, ∀ r, |r| ≤ |d| → g.Φ r x ∉ inlet c) →
        Move dom p Y I D (g.Φ d) ∧ MapsTo (g.Φ d) D (closure Ω))
    (hc : IsCompact C) (hi : C ⊆ closure Ω) (ht : 0 ≤ t)
    (hs : ∀ x ∈ C, ∀ r ∈ Icc 0 t, g.Φ r x ∉ inlet c) :
    Move dom p Y I C (g.Φ t) ∧ MapsTo (g.Φ t) C (closure Ω) := by
  obtain ⟨δ,hδ,hclear⟩ := extend_clear (g := g) hc ht hs
  obtain ⟨n,hn⟩ := exists_nat_gt (t / δ)
  have hn' : 0 < (n:ℝ) := lt_of_le_of_lt (div_nonneg ht hδ.le) hn
  let d := t/n
  have hd : 0 ≤ d := div_nonneg ht hn'.le
  have hd' : d < δ := (div_lt_iff₀ hn').mpr (by rw [mul_comm]; exact (div_lt_iff₀ hδ).mp hn)
  have he : (n:ℝ) * d = t := mul_div_cancel₀ _ hn'.ne'
  have h (i : ℕ) (hi' : i ≤ n) :
      Move dom p Y I C (g.Φ (i*d)) ∧ MapsTo (g.Φ (i*d)) C (closure Ω) := by
    induction i with
    | zero =>
      rw [Nat.cast_zero,zero_mul,show g.Φ 0 = id from funext g.identity]
      exact ⟨identity dom p Y I C,fun _ hx => hi hx⟩
    | succ i ih =>
      obtain ⟨hm,hp⟩ := ih (Nat.le_of_succ_le hi')
      have ht' : (i:ℝ)*d + d ≤ t := by
        have h₀ : ((i+1:ℕ):ℝ) ≤ n := Nat.cast_le.mpr hi'
        simpa only [Nat.cast_add,Nat.cast_one,add_mul,one_mul,he] using
          mul_le_mul_of_nonneg_right h₀ hd
      have hs' : ∀ x ∈ g.Φ (i*d) '' C, ∀ r, |r| ≤ |d| → g.Φ r x ∉ inlet c := by
        rintro _ ⟨x,hx,rfl⟩ r hr
        rw [← g.group]
        rw [abs_of_nonneg hd,abs_le] at hr
        exact hclear x hx _ ⟨by linarith only [hd',hr.1,mul_nonneg (Nat.cast_nonneg (α := ℝ) i) hd],
          by linarith only [hr.2,ht']⟩
      obtain ⟨h₁,h₂⟩ := step _ (hc.image hm.cont) (image_subset_iff.mpr hp) d hd hs'
      have ht'' : g.Φ ((↑(i+1:ℕ):ℝ)*d) = g.Φ d ∘ g.Φ (i*d) := by
        funext x
        rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm,g.group,Function.comp_apply]
      rw [ht'']
      exact ⟨hm.comp h₁,fun _ hx => h₂ (mem_image_of_mem _ hx)⟩
  exact he ▸ h n le_rfl

variable {q : ℝ → ℝ} {g : Extension.Flow K ψ}

theorem local_move (hY : ProfileLift p Y) (hq : Direction dom p Y I q)
    (hs : Weighted p q s) (ht : 0 ≤ t) (hz : EqOn g.Z (Extension.field s.ψ) (closure Ω))
    (hc : IsCompact C) (hi : C ⊆ closure Ω)
    (hclear : ∀ x ∈ C, ∀ b, |b| ≤ |t| → g.Φ b x ∉ inlet c) :
    Move dom p Y I C (g.Φ t) := by
  have hg := positive_source (g := g) hs hz
  have h : Moves (SingleControl.Chart.sources Ω (inlet c)) (inlet c)ᶜ C (g.Φ t) :=
    .flow g hg t hclear
  refine ⟨continuous_moves h,SingleControl.Chart.word_area h,
    SingleControl.Chart.word_inside dom (inlet_closed c).isOpen_compl (disjoint c) h,?_⟩
  intro l v hm ha hb
  let δ (n : ℕ) := 1/((n:ℝ)+1)
  have hδ : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have h' := approximate_field (g := g) hY hq hs ht hz
  choose b hv hv' he using fun n => h'.approximate g hg (disjoint c) hc hi hclear l hm
    (show 0 < δ n by unfold δ; positivity)
  apply Link.limit hv (fun n => (hv' n).trans ha.symm)
  intro x hx
  rw [ha] at hx
  rw [hb hx]
  exact tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero (fun _ => dist_nonneg) (fun n => (he n x hx).le) hδ)


end SingleControl.ClearanceBridge.Playback
