module
public import SingleControl.SignedRealizationProbe

/-! # Available traces and Poisson brackets on the signed inlet -/

@[expose] public noncomputable section
namespace SingleControl.SignedRealization
open Set Filter Metric MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Reversal SingleControl.JointWall SingleControl.Bracket
open SingleControl.Cone.Rough SingleControl.Reset Planar.ArcControl
open SingleControl.Signed (Approximable Played Links through continuous_moves zero_field inlet_closed
  disjoint move_sub scalar Positive positive_source positive_weighted field_neg extend_clear)
open scoped Topology ContDiff

variable {Ω Γ E C D K : Set Plane} {c : Arcs Ω Γ} {p : Densities c}
  {dom : Domain Ω Γ} {Y : H Ω} {ψ χ : Plane → ℝ} {s : Switched.Stream}
  {r t ε δ a : ℝ} {φ : ℝ → ℝ} {l u v : Cut.Passage Ω}

variable {I : Law p}


open SingleControl.Separate
variable {q q' : ℝ → ℝ} {r' : Switched.Stream}

private theorem along {g : Extension.Flow (closure Ω) ψ} {h : Extension.Flow (closure Ω) χ}
    {X' Z' : Plane → Plane} (hg : g.Z ∈ probes dom p Y I) (hh : h.Z ∈ probes dom p Y I)
    (hx : EqOn g.Z X' (closure Ω)) (hz : EqOn h.Z Z' (closure Ω))
    (hs : ContDiff ℝ ∞ X') (ht : ContDiff ℝ ∞ Z') :
    Generated dom p Y I (Bracket.commutator X' Z') := by
  have he : EqOn (Bracket.commutator g.Z h.Z) (Bracket.commutator X' Z') Ω := by
    intro x hm
    have hw : g.Z =ᶠ[𝓝 x] X' := (dom.isOpen.eventually_mem hm).mono fun _ m => hx (subset_closure m)
    have hv : h.Z =ᶠ[𝓝 x] Z' := (dom.isOpen.eventually_mem hm).mono fun _ m => hz (subset_closure m)
    rw [Bracket.commutator,Bracket.commutator,hw.fderiv_eq,hv.fderiv_eq,hw.eq_of_nhds,hv.eq_of_nhds]
  have he' := he.closure (Signed.comm_smooth g.smooth h.smooth).continuous
    (Signed.comm_smooth hs ht).continuous
  exact (ApproximatesOn.of_mem (bracket_mem g h (inlet_closed c).isOpen_compl hg hh)).congr
    (he'.mono inter_subset_right)

/-- A trace already available for one harmonic lift remains available for
the unique lift recovered in later constructions. -/
theorem extended_mem (hY : ProfileLift p Y) (hq : Available dom c Y I.φ q)
    (ht : Inlet.Trace c q) (hs : Weighted p q s)
    (dom' : Domain Ω Γ) (Y' : H Ω) (hY' : ProfileLift p Y') :
    (s.extend dom'.bounded.closure).Z ∈ probes dom' p Y' I := by
  obtain rfl := hY.unique hY' dom
  exact ⟨q,hq,ht,s,hs,fun x hx => (s.extend dom'.bounded.closure).agree x hx⟩

/-- Any individual available trace gives both signs of motion. -/
theorem available_probe (hY : ProfileLift p Y) (hq : Available dom c Y I.φ q)
    (ht : Inlet.Trace c q) (hs : Weighted p q s) (hp : tsupport q ⊆ Ioo 0 c.L) :
    ∃ k : Probe I, V dom p k = components c (-Jgrad s.ψ) := by
  refine ⟨⟨s,trace_ends hs hp,?_⟩,rfl⟩
  intro d Z hZ C t hc hi ht' g hs'
  have hz : g.Z ∈ probes d p Z I := extended_mem hY hq ht hs d Z hZ
  refine subdivide g ?_ hc hi ht' hs'
  intro D hD hD' r hr hsafe
  exact ⟨probe_move hZ hD hD' (.flow g hz r hsafe),
    SingleControl.Chart.preserve d (inlet_closed c).isOpen_compl (disjoint c)
      (.flow g (probes_sub hz) r hsafe) hD'⟩

/-- The two traces need only individual availability. This also covers
the disjoint compact supports used in the rigidity argument. -/
theorem bracket_probe (hY : ProfileLift p Y) (hq : Available dom c Y I.φ q)
    (ht : Inlet.Trace c q) (hs : Weighted p q s) (hq' : Available dom c Y I.φ q')
    (ht' : Inlet.Trace c q') (hr : Weighted p q' r')
    (hp : tsupport q ⊆ Ioo 0 c.L) (hp' : tsupport q' ⊆ Ioo 0 c.L) :
    ∃ k : Probe I, V dom p k = components c (Jgrad (physicalPoisson s.ψ r'.ψ)) := by
  let σ : Switched.Stream :=
    ⟨-physicalPoisson s.ψ r'.ψ,(poisson_smooth s.smooth r'.smooth).neg⟩
  refine ⟨⟨σ,?_,?_⟩,?_⟩
  · obtain ⟨D,hd,hz⟩ := trace_ends hs hp
    obtain ⟨D',hd',hz'⟩ := trace_ends hr hp'
    refine ⟨D ∩ D',hd.inter hd',fun x hx hv => neg_eq_zero.mpr ?_⟩
    exact Signed.wall_bracket (s := s) (z := r') dom (hd.op.inter hd'.op)
      (fun x hx h => hz x hx h.1) (fun x hx h => hz' x hx h.2) hx hv
  · intro d Z hZ C t hc hi ht₀ g hsafe
    have hg := along (g := s.extend d.bounded.closure) (h := r'.extend d.bounded.closure)
      (extended_mem hY hq ht hs d Z hZ) (extended_mem hY hq' ht' hr d Z hZ)
      (fun x hx => (s.extend d.bounded.closure).agree x hx)
      (fun x hx => (r'.extend d.bounded.closure).agree x hx)
      (Extension.field_smooth s.smooth) (Extension.field_smooth r'.smooth)
    have he : Generated d p Z I g.Z := by
      apply (ApproximatesOn.smul hg (-1)).congr
      intro x hx
      rw [g.agree x hx.2,show σ.ψ = -physicalPoisson s.ψ r'.ψ from rfl,field_neg,neg_one_smul,
        Pi.neg_apply,Pi.neg_apply,poisson_field (s.smooth.contDiffAt.of_le (by simp))
          (r'.smooth.contDiffAt.of_le (by simp))]
      rfl
    exact ⟨he.move (q := g) hZ hc hi ht₀ hsafe,
      fun x hx => he.closed (q := g) (hi hx) ht₀ (hsafe x hx)⟩
  · change components c (-Jgrad (-physicalPoisson s.ψ r'.ψ)) = _
    apply congrArg (components c)
    funext x
    rw [Pi.neg_apply,Jgrad_eq,Jgrad_eq,field_neg,Pi.neg_apply]
    ext i
    fin_cases i <;> simp [vector]

end SingleControl.SignedRealization
