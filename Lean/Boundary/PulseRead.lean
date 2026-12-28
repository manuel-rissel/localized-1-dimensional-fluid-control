module

public import Boundary.PulseTransverse
public import Boundary.LastWall
public import Boundary.TrackRun
public import Boundary.Reading
public import Boundary.TimedArc
public import Boundary.TransportContraction
public import Boundary.WeakLifts

/-!
# Reading the switched transport along a reference orbit

Fix a sequence of boundary programmes. A single exceptional null set
covers grazing, the junctions, and all choices of representatives.
On its complement the last crossing determines the terminal value
simultaneously for every member of the sequence.
-/

@[expose] public section

variable [spatialPair : LocalizedBoundary.GatePair]

namespace LocalizedBoundary
open Set Spatial MeasureTheory

variable {Ω Γ : Set Plane} {c : Chart Ω Γ} {w : HarmonicLifts c}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

set_option maxHeartbeats 1200000 in
theorem pulse_read (l : TraceLifts w) {S : ℝ} (hd : Characteristics.Coordinates w.flow S)
    {n : ℕ} (hn : 0 < n) {a : E →ᵃ[ℝ] (Plane → ℝ)}
    (ha : ∀ p, Continuous (a p) ∧ tsupport (a p) ⊆ Ioo 0 S ×ˢ Ioo (1/2) (3/4))
    (q : TestSpace Ω) (p : ℕ → E) :
    ExactRead S (referenceVelocity w S n) q
      (fun j t y => incoming (a (p j)) S n t * l.scalar.ζ y)
      (fun j => ((w.switched (w.pullbacks S)).fields.geometry hd).terminal hd q.val ha n (p j)) := by
  let dom := w.mean.dom
  have hS := hd.positive
  let g := pulseFlow w S n hS hn
  let d := (w.switched (w.pullbacks S)).fields.system
  have hd' := div_pos hS (Nat.cast_pos.mpr hn)
  have hj := d.jacobian _ hd'
  obtain ⟨L,_,hr⟩ := g.arcs dom (referenceVelocity_smooth w S n) hS
  have hstage : (d.geometry hd).stage n = d.motion.stage hd.opened hd' hj := by
    simp only [SwitchedMotion.geometry,dite_eq_left hn]
  have hterm (j : ℕ) := (d.geometry hd).terminal_ae hd ha q.val n (p j)
  have hrep : ∀ᵐ y ∂(volume : Measure Plane), y ∈ Ω → representative Ω q y = q.val y :=
    (ae_restrict_iff' dom.isOpen.measurableSet).mp (representative_spec dom.isOpen q).2.2.2
  have init := (pulse_area w hS hn S 0).quasiMeasurePreserving.ae hrep
  filter_upwards [pulse_transverse w hS hn,ae_restrict_mem dom.isOpen.measurableSet,
    ae_all_iff.mpr hterm,ae_restrict_of_ae init] with x htr hx hte hinit
  let γ := fun t => g.move S t x
  have hγ : Continuous γ :=
    g.smooth.continuous.comp ((continuous_const.prodMk continuous_id).prodMk continuous_const)
  have hfin : γ S = x := g.identity _ _
  have h₀ : γ 0 ∉ frontier Ω := by
    simpa [cycleTime,γ,g] using htr.1 0 hn 0 (by decide)
  have track := pulse_track w hS hn S x
  have ht (j : ℕ) : (d.geometry hd).terminal hd q.val ha n (p j) x =
      (d.motion.stage hd.opened hd' hj).run c (S/n) q.val (a (p j)) n (γ S) := by
    rw [hfin, ← hstage]
    exact hte j
  have ha' := hr S (right_mem_Icc.mpr hS.le) x hx
  have hi : γ S ∈ Ω := hfin.symm ▸ hx
  rcases last_wall dom.isOpen hS hγ hi h₀ htr.2 with inside | ⟨t,ht',hit,after,b,hb,hbt,outside⟩
  · have hi₀ := inside 0 (left_mem_Icc.mpr hS.le)
    refine ⟨0,L,_,ha' 0 (left_mem_Icc.mpr hS.le), .inl ⟨rfl,⟨γ 0,hi₀,by simp [γ],?_⟩,?_⟩⟩
    · intro j
      exact (ht j).trans ((track.old_run hd.opened hd' hj hn inside (a (p j)) q.val).trans
        (hinit hi₀).symm)
    intro s hs y hy he
    have he' : y = γ (0+s) := vectorEquiv.injective he
    rw [he',dom.isOpen.frontier_eq] at hy
    exact hy.2 (inside _ ⟨by linarith [hs.1],by linarith [hs.2]⟩)
  refine ⟨b,L,_,ha' b ⟨hb.1,hb.2.trans ht'.2⟩, .inr ⟨?_,t-b,⟨by linarith,by linarith [ht'.2]⟩,
    γ t,hit,by simp [γ],?_,?_⟩⟩
  · intro y hy he
    have he' : y = γ (b+0) := vectorEquiv.injective he
    rw [he',add_zero] at hy
    exact outside _ ⟨le_rfl,hbt⟩ hy
  · intro s hs y hy he
    have he' : y = γ (b+s) := vectorEquiv.injective he
    rw [he'] at hy
    rcases lt_trichotomy (b+s) t with hlt | heq | hgt
    · exact False.elim (outside _ ⟨by linarith [hs.1],hlt⟩ (frontier_subset_closure hy))
    · exact ⟨by linarith,by rw [he',heq]⟩
    rw [dom.isOpen.frontier_eq] at hy
    exact False.elim (hy.2 (after _ ⟨hgt,by linarith [hs.2]⟩))
  · intro j
    rw [add_sub_cancel]
    exact (ht j).trans (track.entry_run hd.opened hd' hj hn l.scalar ht' hit after htr.1
      (ha (p j)).2 q.val)

end LocalizedBoundary
