module
public import SingleControl.ClearanceBridgeVaryFlow

/-! # Normalized backward trajectories and compact families of fields -/

@[expose] public noncomputable section
namespace SingleControl.ClearanceBridge.Vary
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff Topology InnerProductSpace

open SingleControl.Reversal SingleControl.Cone.Transition

open SingleControl.SignedRealization (Law)
open SingleControl.Cone.Rough Planar.ArcControl Metric

variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p : Densities c} {I : Law p}
  {dom : Domain Ω Γ} {Y : H Ω} {A : Type} [TopologicalSpace A]
  {D : Set (A × Plane)} {W U : A → Plane → Plane} {l v : A → Cut.Passage Ω}
  {S : A → ℝ} {ε δ t T : ℝ}

variable {g k : Leg dom p Y I} {F : A → Leg dom p Y I} {i j : A} {x y : Plane}

def velocity (g : Leg dom p Y I) (x : Plane) : Plane := g.duration • (-g.Z x)

def phase (g : Leg dom p Y I) (hY : ProfileLift p Y) (t : ℝ) (x : Plane) : Plane :=
  g.back hY (g.duration*t) x

def Family (F : A → Leg dom p Y I) : Prop :=
  Continuous (fun q : A × (closure Ω) => velocity (F q.1) q.2)

def Avoid (hY : ProfileLift p Y) (D : Set (A × Plane)) (F : A → Leg dom p Y I) : Prop :=
  ∀ i x, (i,x) ∈ D → ∀ t ∈ Icc (0:ℝ) 1, phase (F i) hY t x ∉ inlet c

theorem start (g : Leg dom p Y I) (hY : ProfileLift p Y) (x : Plane) :
    phase g hY 0 x = x := by rw [phase,mul_zero,g.start_back]

theorem phase_continuous (g : Leg dom p Y I) (hY : ProfileLift p Y) :
    Continuous (Function.uncurry (phase g hY)) :=
  (SignedRealization.motion dom p (g.canonical hY)).joint.continuous.comp
    ((continuous_const.mul continuous_fst).prodMk continuous_snd)

theorem velocity_lip (g : Leg dom p Y I) :
    ∃ L ≥ 0, ∀ x ∈ closure Ω, ∀ y ∈ closure Ω,
      ‖velocity g x - velocity g y‖ ≤ L * ‖x-y‖ := by
  obtain ⟨L,hL⟩ := g.lip _ dom.bounded.isCompact_closure
  refine ⟨g.duration * L,mul_nonneg g.pos L.coe_nonneg,?_⟩
  intro x hx y hy
  have h := hL.dist_le_mul x hx y hy
  rw [dist_eq_norm,dist_eq_norm,Pi.neg_apply,Pi.neg_apply] at h
  rw [velocity,velocity,← smul_sub,norm_smul,Real.norm_of_nonneg g.pos,mul_assoc]
  exact mul_le_mul_of_nonneg_left h g.pos

theorem phase_valid (hY : ProfileLift p Y) (hx : x ∈ closure Ω)
    (ht : 0 ≤ t) (hp : ∀ r ∈ Ico 0 t, phase g hY r x ∉ inlet c) :
    phase g hY t x ∈ closure Ω := by
  have hZ : (SignedRealization.motion dom p (g.canonical hY)).Z ∈
      SingleControl.Chart.sources Ω (inlet c) := by
    apply Signed.positive_source (g := SignedRealization.motion dom p (g.canonical hY)) g.trace
    intro y hy
    rw [g.field hY hy,Pi.neg_apply,g.agrees hy,Pi.neg_apply,neg_neg]
  by_cases hz : t = 0
  · rwa [hz,start]
  have ht' := lt_of_le_of_ne ht (Ne.symm hz)
  have hh : t ∈ closure (Ico (0:ℝ) t) := by rw [closure_Ico ht'.ne]; exact right_mem_Icc.mpr ht
  have hc := (phase_continuous g hY).comp (continuous_id.prodMk (continuous_const (y := x)))
  let f : ℝ → Plane := fun r => phase g hY r x
  have hm : MapsTo f (Ico 0 t) (closure Ω) := by
    intro r hr
    change phase g hY r x ∈ _
    refine (preserve dom hZ ?_ hx).1
    rw [uIcc_of_le (mul_nonneg g.pos hr.1)]
    intro b hb
    rcases eq_or_lt_of_le g.pos with h|h
    · have ha : b = 0 := by simpa [← h] using hb
      rw [ha]
      simpa only [phase,Leg.back,mul_zero] using hp 0 ⟨le_rfl,ht'⟩
    have hi := (div_le_iff₀' h).mpr hb.2
    simpa only [phase,Leg.back,mul_div_cancel₀ _ h.ne'] using
      hp (b/g.duration) ⟨div_nonneg hb.1 h.le,hi.trans_lt hr.2⟩
  exact isClosed_closure.closure_subset ((hm.closure hc) hh)

theorem phase_deriv (hY : ProfileLift p Y) (g : Leg dom p Y I)
    (hx : phase g hY t x ∈ closure Ω) :
    HasDerivAt (fun r => phase g hY r x) (velocity g (phase g hY t x)) t := by
  have h := Signed.clock_curve (SignedRealization.motion dom p (g.canonical hY)) g.duration x t
  unfold phase Leg.back at hx
  rw [g.field hY hx,Pi.neg_apply] at h
  exact h

theorem phase_clear (hY : ProfileLift p Y) (ht : 0 ≤ t)
    (hp : ∀ r ∈ Icc 0 t, phase g hY r x ∉ inlet c) :
    ∀ r ∈ Icc 0 (g.duration*t), g.back hY r x ∉ inlet c := by
  intro r hr
  rcases eq_or_lt_of_le g.pos with h|h
  · have ha : r = 0 := by simpa [← h] using hr
    rw [ha]
    simpa only [phase,mul_zero] using hp 0 ⟨le_rfl,ht⟩
  have hi := (div_le_iff₀' h).mpr hr.2
  simpa only [phase,mul_div_cancel₀ _ h.ne'] using hp (r/g.duration) ⟨div_nonneg hr.1 h.le,hi⟩

theorem phase_act [CompactSpace A] [T2Space A] (hY : ProfileLift p Y)
    (hD : IsCompact D) (hi : ∀ i x, (i,x) ∈ D → x ∈ closure Ω)
    (hs : Continuous S) (hS : ∀ i, 0 ≤ S i)
    (hp : ∀ i x, (i,x) ∈ D → ∀ t ∈ Icc 0 (S i), phase g hY t x ∉ inlet c) :
    Act dom p Y I D (fun i => phase g hY (S i)) := by
  let f := SignedRealization.motion dom p (g.canonical hY)
  have he : EqOn f.Z (Extension.field g.s.ψ) (closure Ω) := by
    intro y hy
    rw [g.field hY hy,Pi.neg_apply,g.agrees hy,Pi.neg_apply,neg_neg]
  exact direction (g := f) hY g.permitted g.trace he hD hi
    (continuous_const.mul hs) (fun i => mul_nonneg g.pos (hS i))
    (fun i t ht x hx => phase_clear hY (hS i) (hp i x hx) t ht)

end SingleControl.ClearanceBridge.Vary
