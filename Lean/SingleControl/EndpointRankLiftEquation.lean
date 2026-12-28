module
public import SingleControl.EndpointRankLift

/-! # Agreement of the lifted affine equation with Navier–Stokes -/

@[expose] public noncomputable section
namespace SingleControl.EndpointRank
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology ContDiff

variable {Ω Γ : Set Plane} {a T ν : ℝ} {A B : Background Ω}
  {F J : ℝ → H Ω} {dom : Domain Ω Γ}
local notation "τ" => volume.restrict (Icc (0:ℝ) (T-a))

theorem wallDrift_ae (dom : Domain Ω Γ) (ht : 0 < T-a) (m : Action A) (n : Action B)
    (u : space a T true) :
    ∀ᵐ t ∂τ, ∀ z : Scalar Ω, wallDrift dom ht n (weaken a T true u) t z =
      turnField Ω (m.mixed n 0 (Wall.scale u.val (a+t)) (dom.tangent z).val) := by
  let b := amplitude a T (weaken a T true u)
  filter_upwards [multiple_ae ht (mixedOperator dom n) b,
    ae_restrict_mem measurableSet_Icc] with t h hm z
  exact (congrArg (fun L : Scalar Ω →L[ℝ] H Ω => L z) (h hm)).trans
    (mixed_zero dom m n _ z).symm

theorem wallForce_ae (ht : 0 < T-a) (ν : ℝ) (m : Action A) (n : Action B)
    (hf : MemLp (fun t => F (a+t)) 2 τ) (u : space a T true) :
    ⇑(wallForce ht ν n (hf.toLp _) (weaken a T true u)) =ᵐ[τ]
      fun t => turnField Ω (F (a+t) + m.offset n ν 0 (Wall.scale u.val (a+t)) 0
        (deriv (Wall.scale u.val) (a+t))) := by
  let b := amplitude a T (weaken a T true u)
  let d := rate a T (weaken a T true u)
  let X₁ := multiple ht (n.M B.j.val) (b*b)
  let X₂ := multiple ht (ν • n.L) b
  let X₃ := multiple ht (B.j.val 0) d
  let G := hf.toLp _
  filter_upwards [rotate_ae (G + (X₁-X₂-X₃)),Lp.coeFn_add G (X₁-X₂-X₃),
    Lp.coeFn_sub (X₁-X₂) X₃,Lp.coeFn_sub X₁ X₂,hf.coeFn_toLp,
    multiple_ae ht (n.M B.j.val) (b*b),multiple_ae ht (ν • n.L) b,
    multiple_ae ht (B.j.val 0) d,ae_restrict_mem measurableSet_Icc]
    with t hr hp hs hx hF h₁ h₂ h₃ hm
  refine hr.trans (congrArg (turnField Ω) (hp.trans (congrArg₂ (· + ·) hF ?_)))
  rw [offset_zero,← rate_at u hm]
  exact hs.trans (congrArg₂ (· - ·) (hx.trans (congrArg₂ (· - ·) (h₁ hm) (h₂ hm))) (h₃ hm))

theorem lifted_evolves (p : Products dom) (ht : 0 < T-a) (m : Action A) (n : Action B)
    (hf : MemLp (fun t => F (a+t)) 2 τ) (u : space a T true)
    {v : X Ω} {e : EnergyVelocity Ω ν (T-a) (val Ω v) J} (q : CurlPath e)
    (hj : ∀ t ∈ Icc 0 (T-a), J t = F (a+t) +
      m.load n ν 0 (Wall.scale u.val (a+t)) 0 (deriv (Wall.scale u.val) (a+t))
        (dom.tangent (q.z t))) :
    Evolves p ht ν (curl Ω v) (wallDrift dom ht n (weaken a T true u))
      (wallForce ht ν n (hf.toLp _) (weaken a T true u)) (path q) := by
  apply curl_evolves p ht q
  filter_upwards [wallDrift_ae dom ht m n u,wallForce_ae ht ν m n hf u,
    ae_restrict_mem measurableSet_Icc] with t hD hG hm
  rw [hj t hm,hD,hG,Action.load,← add_assoc,map_add,add_comm]

end SingleControl.EndpointRank
