module
public import SingleControl.FoldCauchy
public import SingleControl.FoldSeed
public import SingleControl.FoldContinue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Cancellation of the Dirichlet Green function on the common component -/
@[expose] public noncomputable section
namespace SingleControl.Fold
open Set Filter LocalizedBoundary LocalizedBoundary.Spatial Planar.ArcControl
open SingleControl.Rigidity SingleControl.Separate SingleControl.Tied
open FlowAnalysis.PlanarHarmonic
open scoped ContDiff Topology

variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p : Densities c} {dom : Domain Ω Γ}
  {ι : Type} [Fintype ι] {F : Family dom p ι}

variable {Q : Placement F} {G H : Plane → ℝ} {z : Plane}

theorem lap_local {x : Plane} (he : H =ᶠ[𝓝 x] G) :
    coordinateLaplacian H x = coordinateLaplacian G x := by
  have h : fderiv ℝ H =ᶠ[𝓝 x] fderiv ℝ G := he.fderiv
  simp only [coordinateLaplacian,iteratedFDeriv_two_apply,h.fderiv_eq]

def part (Q : Placement F) (H : Plane → ℝ) (j : ι) (x : Plane) :=
  F.e j * H ((Q.S j).act x)

theorem part_smooth (Q : Placement F) (hh : ContDiff ℝ ∞ H) (j : ι) :
    ContDiff ℝ ∞ (part Q H j) := contDiff_const.mul (hh.comp (Q.S j).smooth)

theorem part_lap (Q : Placement F) (hh : ContDiff ℝ ∞ H) (j : ι) (x : Plane) :
    coordinateLaplacian (part Q H j) x = F.e j * coordinateLaplacian H ((Q.S j).act x) := by
  have hp := lap_scale (hh.comp (Q.S j).smooth) (F.e j) 0 x
  simp only [add_zero, (Q.S j).lap hh] at hp
  exact hp

theorem part_wall (Q : Placement F) (hh : ContDiff ℝ ∞ H) (j : ι)
    {s : ℝ} (hs : s ∈ Ioo F.a F.b) :
    wallD c (part Q H j) s = F.e j * wallD c H (F.e j*s+F.d j) := by
  rw [← move_wall Q j hh hs]
  unfold wallD
  have hd := ((hh.comp (Q.S j).smooth).differentiable (by simp) (c.ξ s)).hasFDerivAt
  rw [show fderiv ℝ (part Q H j) (c.ξ s) =
    F.e j • fderiv ℝ (H ∘ (Q.S j).act) (c.ξ s) from (hd.const_mul (F.e j)).fderiv,
    smul_apply,smul_eq_mul]

theorem sum_wall (Q : Placement F) (hh : ContDiff ℝ ∞ H)
    {s : ℝ} (hs : s ∈ Ioo F.a F.b) :
    wallD c (∑ j, part Q H j) s = ∑ j, F.e j * wallD c H (F.e j*s+F.d j) := by
  have hd (j) (_ : j ∈ Finset.univ) := (part_smooth Q hh j).differentiable (by simp) (c.ξ s)
  simp only [wallD,fderiv_sum hd,sum_apply]
  exact Finset.sum_congr rfl fun j _ => part_wall Q hh j hs

theorem sum_smooth (Q : Placement F) (hh : ContDiff ℝ ∞ H) :
    ContDiff ℝ ∞ (∑ j, part Q H j) := by
  rw [show (∑ j, part Q H j) = (fun x => ∑ j, part Q H j x) by ext; simp]
  exact ContDiff.sum fun j _ => part_smooth Q hh j

theorem Room.green_sum (r : Room Q) (P : Pole.Green Ω z G) (hz : z ∈ Ω)
    (hzero : ∀ q : Test F, q.U.ψ z = 0) :
    ∀ x ∈ r.D, (∀ j, (Q.S j).act x ≠ z) → (∑ j, F.e j * G ((Q.S j).act x)) = 0 := by
  obtain ⟨W,U,A,hw,hwz,hwΩ,ho,hc,hu,hi,hp,ha,hm⟩ := seed r hz
  obtain ⟨H,hh,he⟩ := P.regularize W (hw.mem_nhds hwz)
  have loc {y} (hy : y ∉ closure W) : H =ᶠ[𝓝 y] G :=
    (isClosed_closure.isOpen_compl.eventually_mem hy).mono
      fun _ h => he (fun hh' => h (subset_closure hh'))
  have outside {s} (hs : s ∈ Ioo 0 c.L) : c.ξ s ∉ closure W :=
    fun h => (Placement.arc_front dom hs).2 (dom.isOpen.interior_eq.symm ▸ hwΩ h)
  have hv (s) (hs : s ∈ Ioo F.a F.b) : (∑ j, part Q H j) (c.ξ s) = 0 := by
    rw [Finset.sum_apply]
    apply Finset.sum_eq_zero
    intro j _
    have hx := F.inside j s hs
    rw [part,Q.point j s hs,(loc (outside hx)).eq_of_nhds,
      P.wall _ (Placement.arc_front dom hx),mul_zero]
  have hn (s) (hs : s ∈ Ioo F.a F.b) : wallD c (∑ j, part Q H j) s = 0 := by
    rw [sum_wall Q hh hs]
    refine Eq.trans ?_ (flux P hz hzero s hs)
    apply Finset.sum_congr rfl
    intro j _
    unfold wallD
    rw [(loc (outside (F.inside j s hs))).fderiv_eq]
  have hz' (x) (hx : x ∈ U) (j) : (Q.S j).act x ≠ z := by
    intro h
    exact hm x hx j (h.symm ▸ subset_closure hwz)
  have hl (x) (hx : x ∈ U) : coordinateLaplacian (∑ j, part Q H j) x = 0 := by
    rw [lap_sum _ (part_smooth Q hh)]
    apply Finset.sum_eq_zero
    intro j _
    rw [part_lap Q hh j, lap_local (loc (hm x hx j)),
      P.harmonic _ (r.maps j (hi hx)) (hz' x hx j),mul_zero]
  obtain ⟨E,he',hne,hs⟩ := hp.outside
  have hd := cauchy_zero dom ho hc (hi.trans r.sub) hp.op hp.conn hp.cross he' hne hs
    (sum_smooth Q hh) (fun x hx => hl _ (hx.elim id (fun h => hp.inside h)))
    (normal_zero F (sum_smooth Q hh) hv hn ha)
  apply continue_sum r P hz
  refine ⟨U,ho,hu,hi,fun x hx => ⟨hz' x hx,?_⟩⟩
  have hv' := hd hx
  rw [Finset.sum_apply] at hv'
  refine Eq.trans ?_ hv'
  exact Finset.sum_congr rfl fun i _ => congrArg (F.e i * ·) (loc (hm x hx i)).eq_of_nhds.symm

end SingleControl.Fold

