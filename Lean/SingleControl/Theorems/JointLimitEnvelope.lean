module
public import SingleControl.Theorems.JointPacketPassive

/-! # Uniform envelope on every member of the physical train -/

@[expose] public noncomputable section
namespace SingleControl.SignedRealization
open SingleControl.CollarWave SingleControl.Signed
open Set Filter Metric MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse.Cartesian SingleControl.Cone.Rough
open Planar.ArcControl SingleControl.Separate SingleControl.Cone.Passive
open scoped Topology ContDiff

variable {Ω E Γ : Set Plane} {dom : Domain (interior Ω) Γ}
    {c : Arcs (interior Ω) Γ} {p : Densities c} {I : Law p}
    {L δ t h u τ T M N α l Q gain r R B₁ B₂ J O R₀ D A : ℝ}
    {K K₀ U : Set ℝ} {φ b ψ χ : ℝ → ℝ} {f : Frame L}
    {tube : Tube f Ω E δ} {v₀ : Setup f c p I.φ}
    {B : Inlet.Band p t} {i j : Inlet.Fibre p t}
    {F : Finset (Probe I)} {e : Persistent dom B F U} {q : Window B U u}
    {a : Aligned f c v₀.θ} {band : Band f (interior Ω) E δ R₀}
    {prep : Calibration.Preparation b} {m : Cut.OutwardLift p v₀.Y₀}
    {b₀ : ↥F → ℝ} {Φ : Inlet.Fibre p t → ℝ → ℝ} {G : LevelGrid K₀ K h}
variable {ι : Type} [Fintype ι] {Ψ : ι → ℝ → ℝ}


open SingleControl.Pulse
open scoped InnerProductSpace
variable [Live I B j U]
  (S : JointSources tube v₀ q e j K₀ K prep Ψ χ τ T h M gain r R B₂ J O)
  {s : Pulse.Slot} {v : ℝ}

private theorem envelope_sum {ρ H : ℝ} (hρ : 0 < ρ) (hH : 0 ≤ H)
    {p : ι → Plane → ℝ} (hp : ∀ i, Envelope f Ω E δ ρ H (p i)) :
    Envelope f Ω E δ ρ (Fintype.card ι * H) (fun x => ∑ i, p i x) := by
  have aux (x : Plane) (d : ℝ) (hx : ∀ i, |p i x| ≤ H * Real.exp (-(d/ρ)) / ρ) :
      |∑ i, p i x| ≤ Fintype.card ι * H * Real.exp (-(d/ρ)) / ρ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => hx i).trans ?_)
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_div_assoc,mul_assoc]
    exact le_of_eq (by ring)
  exact ⟨hρ,mul_nonneg (Nat.cast_nonneg _) hH,
    continuousOn_finsetSum _ fun i _ => (hp i).cont,
    fun s d hd => aux _ d fun i => (hp i).collar s d hd,
    fun x hx => aux x δ fun i => (hp i).core x hx⟩

/-- The common mesh keeps the *sum* under an exponential bound uniform in
the slot, parameters and mesh size. -/
theorem JointSources.envelope (hr : s.r = T^6*h) (hB : 0 ≤ B₂)
    {d : ι → ℝ} (hd : ∀ i, |d i| ≤ O) :
    ∃ W : Flow,
      ContinuousOn (Function.uncurry W) (Flux.times s.stop s.r ×ˢ Ω) ∧
      (∀ t ∈ Flux.times s.stop s.r,
        Envelope f Ω E δ s.r (Fintype.card ι * Calibration.envelope B₂) (W t)) ∧
      ∀ t ∈ Flux.times s.stop s.r, ⇑(S.state s d t) =ᵐ[volume.restrict (interior Ω)] W t := by
  have hh (i : ι) : |d i| ≤ Fintype.card ι * O := by
    have h₁ : (1:ℝ) ≤ Fintype.card ι := by
      exact_mod_cast Nat.succ_le_of_lt (Fintype.card_pos_iff.mpr ⟨i⟩)
    exact (hd i).trans (le_mul_of_one_le_left ((abs_nonneg _).trans (hd i)) h₁)
  have aux (i : ι) : ∃ W : Flow,
      ContinuousOn (Function.uncurry W) (Flux.times s.stop s.r ×ˢ Ω) ∧
      (∀ t ∈ Flux.times s.stop s.r, Envelope f Ω E δ s.r (Calibration.envelope B₂) (W t)) ∧
      ∀ t ∈ Flux.times s.stop s.r,
        ⇑((S.source i).state s (d i) t) =ᵐ[volume.restrict (interior Ω)] W t := by
    obtain ⟨_,_,_,_,_,_,_,_,W,hp,ha⟩ := (S.source i).all s hr (d i) (hh i)
    exact ⟨W,hp.passive.cont,fun _ ht => hp.enveloped ht,ha⟩
  choose W hc he ha using aux
  refine ⟨(fun t x => ∑ i, W i t x),?_,fun t ht => ?_,fun t ht => ?_⟩
  · exact continuousOn_finsetSum _ fun i _ => hc i
  · exact envelope_sum (p := fun i => W i t) s.pos
      (by unfold Calibration.envelope; positivity) fun i => he i t ht
  · unfold state
    filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun i => (S.source i).state s (d i) t),
      ae_all_iff.mpr fun i => ha i t ht] with x hx heq
    simp only [hx,Finset.sum_apply,heq]

end SingleControl.SignedRealization
