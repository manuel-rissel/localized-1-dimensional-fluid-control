module
public import SingleControl.TraceTransportTwo
public import SingleControl.ClearanceBridgeSelector

/-! # The Lie bracket on the whole closed domain -/

@[expose] public noncomputable section
namespace SingleControl.TraceTransport
open Set Filter Topology LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff

open SingleControl.Reversal SingleControl.JointWall SingleControl.Bracket
open SingleControl.Cone.Rough SingleControl.Reset Planar.ArcControl
open SingleControl.SignedRealization SingleControl.Separate

variable {Ω Γ C D K : Set Plane} {c : Arcs Ω Γ} {p : Densities c}
  {dom : Domain Ω Γ} {Y : H Ω} {ψ χ : Plane → ℝ} {s z : Switched.Stream}
  {q q' : ℝ → ℝ} {I : Law p} {X Z : Plane → Plane}

theorem along {g : Extension.Flow (closure Ω) ψ} {h : Extension.Flow (closure Ω) χ}
    (hg : g.Z ∈ probes dom p Y I) (hh : h.Z ∈ probes dom p Y I)
    (hx : EqOn g.Z X (closure Ω)) (hz : EqOn h.Z Z (closure Ω))
    (hs : ContDiff ℝ ∞ X) (ht : ContDiff ℝ ∞ Z) :
    Generated dom p Y I (Bracket.commutator X Z) := by
  have he : EqOn (Bracket.commutator g.Z h.Z) (Bracket.commutator X Z) Ω := by
    intro x hm
    have hw : g.Z =ᶠ[𝓝 x] X := (dom.isOpen.eventually_mem hm).mono fun _ m => hx (subset_closure m)
    have hv : h.Z =ᶠ[𝓝 x] Z := (dom.isOpen.eventually_mem hm).mono fun _ m => hz (subset_closure m)
    rw [Bracket.commutator,Bracket.commutator,hw.fderiv_eq,hv.fderiv_eq,hw.eq_of_nhds,hv.eq_of_nhds]
  have he' := he.closure (Signed.comm_smooth g.smooth h.smooth).continuous
    (Signed.comm_smooth hs ht).continuous
  exact (ApproximatesOn.of_mem (bracket_mem g h (Signed.inlet_closed c).isOpen_compl hg hh)).congr
    (he'.mono inter_subset_right)

theorem commutator_neg (X Z : Plane → Plane) :
    Bracket.commutator (-X) (-Z) = Bracket.commutator X Z := by
  funext x
  simp only [Bracket.commutator,fderiv_neg,Pi.neg_apply,map_neg,neg_apply,neg_neg]

theorem commutator_swap (X Z : Plane → Plane) :
    Bracket.commutator Z X = -Bracket.commutator X Z := by
  funext x
  rw [Pi.neg_apply,Bracket.commutator,Bracket.commutator,neg_sub]

/-- The negative sign on the flow is the reversal in the pullback.
Both fields in the commutator are physical forward velocities. -/
theorem bracket_probe (hY : ProfileLift p Y) (hq : Available dom c Y I.φ q)
    (ht : Inlet.Trace c q) (hs : Weighted p q s) (hq' : Available dom c Y I.φ q')
    (ht' : Inlet.Trace c q') (hr : Weighted p q' z)
    (hp : tsupport q ⊆ Ioo 0 c.L) (hp' : tsupport q' ⊆ Ioo 0 c.L) :
    ∃ k : Probe I, EqOn (-(motion dom p k).Z)
      (Bracket.commutator (-Extension.field s.ψ) (-Extension.field z.ψ)) (closure Ω) := by
  let σ : Switched.Stream :=
    ⟨-physicalPoisson s.ψ z.ψ,(poisson_smooth s.smooth z.smooth).neg⟩
  refine ⟨⟨σ,?_,?_⟩,?_⟩
  · obtain ⟨D,hd,hz⟩ := trace_ends hs hp
    obtain ⟨D',hd',hz'⟩ := trace_ends hr hp'
    refine ⟨D ∩ D',hd.inter hd',fun x hx hv => neg_eq_zero.mpr ?_⟩
    exact Signed.wall_bracket (s := s) (z := z) dom (hd.op.inter hd'.op)
      (fun x hx h => hz x hx h.1) (fun x hx h => hz' x hx h.2) hx hv
  · intro d Z hZ C t hc hi ht₀ g hsafe
    have hg := along (g := s.extend d.bounded.closure) (h := z.extend d.bounded.closure)
      (extended_mem hY hq ht hs d Z hZ) (extended_mem hY hq' ht' hr d Z hZ)
      (fun x hx => (s.extend d.bounded.closure).agree x hx)
      (fun x hx => (z.extend d.bounded.closure).agree x hx)
      (Extension.field_smooth s.smooth) (Extension.field_smooth z.smooth)
    have he : Generated d p Z I g.Z := by
      apply (ApproximatesOn.smul hg (-1)).congr
      intro x hx
      rw [g.agree x hx.2,show σ.ψ = -physicalPoisson s.ψ z.ψ from rfl,Signed.field_neg,
        neg_one_smul,Pi.neg_apply,Pi.neg_apply,poisson_field (s.smooth.contDiffAt.of_le (by simp))
          (z.smooth.contDiffAt.of_le (by simp))]
      rfl
    exact ⟨he.move (q := g) hZ hc hi ht₀ hsafe,
      fun x hx => he.closed (q := g) (hi hx) ht₀ (hsafe x hx)⟩
  · intro x hx
    change -(σ.extend dom.bounded.closure).Z x = _
    rw [(σ.extend dom.bounded.closure).agree x hx,show σ.ψ = -physicalPoisson s.ψ z.ψ from rfl,
      Signed.field_neg,Pi.neg_apply,neg_neg,commutator_neg,
      poisson_field (s.smooth.contDiffAt.of_le (by simp)) (z.smooth.contDiffAt.of_le (by simp))]
    rfl

end SingleControl.TraceTransport
