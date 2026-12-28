module
public import SingleControl.Arclength

/-! # The signed distance chart on the inlet -/

@[expose] public noncomputable section
namespace SingleControl.Separate
open Set LocalizedBoundary.Spatial Planar.ArcControl SingleControl.Rigidity
open scoped ContDiff

variable {Ω Γ : Set Plane} {A : Arc} {κ : ℝ → ℝ} {J : Set ℝ} {s : ℝ}

def wallD (c : Arcs Ω Γ) (f : Plane → ℝ) (s : ℝ) : ℝ :=
  fderiv ℝ f (c.ξ s) (-(inlet c).normal s)

def arcT (A : Arc) (s : ℝ) : Plane := (-A.ny s,A.nx s)

def inwardChart (A : Arc) (s d : ℝ) : Plane := A.point s - d • A.normal s

theorem inwardChart_zero (A : Arc) (s : ℝ) : inwardChart A s 0 = A.point s := by
  simp [inwardChart]

theorem point_derivative (h : Frenet A κ J) (hs : s ∈ J) :
    HasDerivAt A.point (arcT A s) s :=
  (h.dx s hs).prodMk (h.dy s hs)

theorem tangent_derivative (h : Frenet A κ J) (hs : s ∈ J) :
    HasDerivAt (arcT A) (κ s • (-A.normal s)) s := by
  refine ((h.dny s hs).neg.prodMk (h.dnx s hs)).congr_deriv ?_
  ext <;> simp [Arc.normal]

theorem normal_derivative (h : Frenet A κ J) (hs : s ∈ J) :
    HasDerivAt A.normal (κ s • arcT A s) s := by
  refine ((h.dnx s hs).prodMk (h.dny s hs)).congr_deriv ?_
  ext <;> simp [arcT]

theorem inwardChart_s (h : Frenet A κ J) (hs : s ∈ J) (r : ℝ) :
    HasDerivAt (fun t => inwardChart A t r) ((1 - κ s * r) • arcT A s) s := by
  refine ((point_derivative h hs).sub ((normal_derivative h hs).const_smul r)).congr_deriv ?_
  rw [sub_smul,one_smul,smul_smul,mul_comm]

theorem inwardChart_d (A : Arc) (s r : ℝ) : HasDerivAt (inwardChart A s) (-A.normal s) r := by
  refine (((hasDerivAt_id' r).smul_const (A.normal s)).const_sub (A.point s)).congr_deriv ?_
  simp

theorem inlet_normal_smooth (c : Arcs Ω Γ) : ContDiff ℝ ∞ (inlet c).normal := by
  let L (i : Fin 2) : Vec →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 => ℝ) i
  exact ((L 0).contDiff.comp c.regular).prodMk ((L 1).contDiff.comp c.regular)

theorem inwardChart_smooth (c : Arcs Ω Γ) :
    ContDiff ℝ ∞ (fun z : Plane => inwardChart (inlet c) z.1 z.2) :=
  (c.smooth.comp contDiff_fst).sub (contDiff_snd.smul ((inlet_normal_smooth c).comp contDiff_fst))

end SingleControl.Separate
