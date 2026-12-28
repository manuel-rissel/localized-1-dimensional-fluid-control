module
public import SingleControl.ConeHeatBalance
public import SingleControl.PulsePhysicalLoad

/-! # Identification of the two background loads -/

@[expose] public noncomputable section
namespace SingleControl.Cone.Passive
open Set LocalizedBoundary LocalizedBoundary.Spatial MeasureTheory Filter Topology
open scoped InnerProductSpace ContDiff
open Planar.ArcControl SingleControl.Pulse SingleControl.Pulse.Cartesian
open Planar.WallData (read read_ae)
set_option maxHeartbeats 650000

variable {Ω Γ : Set Plane} {Y : Plane → Plane} {ζ : Plane → ℝ} {M : Scalar Ω →L[ℝ] H Ω}
  {z r : Scalar Ω} {D Y₀ : H Ω}
variable {s : Slot} {t : ℝ}

open SingleControl.Cone.Rough
variable {L δ θ : ℝ} {f : Frame L} {A E : Set Plane}
  {c : Arcs (interior A) Γ} {p : Densities c} {φ : ℝ → ℝ}
  {h : Domain (interior A) Γ} {a : Setup f c p φ} {C D₀ : ℝ}

variable {α : ℝ → ℝ} {T : ℝ} {F : ℝ → H (interior A)} {x : X (interior A)}
  {W : ℝ → Scalar (interior A)} {G P : ℝ → H (interior A)}

variable {ι : Type*} [Fintype ι] {S : ι → Slot} {Δ K : ℝ}
  {g : Signals c T} {F₀ : Lp (H (interior A)) 2 (time T)}

variable {R : ℝ → Scalar (interior A) →L[ℝ] H (interior A)}
  {B : V (interior A) T →L[ℝ] Load (interior A) T}
  {v : V (interior A) T} {N H₀ γ β : ℝ} {Z : ℝ → Scalar (interior A)}


theorem Setup.body_wall (a : Setup f c p φ)
    (h : Domain (interior A) Γ) (hg : JointTrace c φ α g) (hf : ⇑F₀ =ᵐ[time T] F) :
    BodyWall F (fun t => α t • pairing h a.q) (Rough.wallLoad h 1 F₀ g) := by
  let u := wallSignal h c T g
  let d := wallMap (interior A) T 1
  filter_upwards [body_eq F₀,Lp.coeFn_add (body (interior A) T F₀) (d u),
    wallMap_ae 1 u,wallSignal_ae h g,hg,hf] with t h₁ h₂ h₄ h₅ h₆ h₇
  intro w
  have he : g t = α t • a.q := by
    apply Lp.ext
    filter_upwards [h₆,Lp.coeFn_smul (α t) a.q,a.trace] with y hy hs hq
    rw [hy,hs,Pi.smul_apply,hq,smul_eq_mul]
  have ht : d u t w = α t * pairing h a.q w := by
    have hi : d u t w = 1 * ⟪g t,traceMap h c (tangent (interior A) w)⟫_ℝ := by
      refine (h₄ w).trans (congrArg (1 * ·) ((dual_eval (u t) w).symm.trans ?_))
      exact (congrArg (fun b => dualInput (interior A) b (tangent (interior A) w)) h₅).trans
        (insertion_eq h (g t) (tangent (interior A) w))
    rw [hi,he,real_inner_smul_left,one_mul,pairing]
  have hy : body (interior A) T F₀ t w = ⟪val (interior A) w,F t⟫_ℝ := by
    rw [h₁,h₇]
    rfl
  exact (congrArg (fun r => r w) h₂).trans (congrArg₂ (·+·) hy ht)

theorem drift_load {Y : ℝ → H (interior A)} (hr : Multiplies T Y R)
    (hb : Transported B R) : DriftLoad Y B := by
  intro v
  filter_upwards [hr,hb v] with t ht hv
  intro w
  let z := curl (interior A) (v t)
  have hp : Flux.Product z (Y t) := (Lp.memLp (R t z)).ae_eq (ht z)
  have hd : R t z = Flux.term z (Y t) := Lp.ext (EventuallyEq.trans (ht z) hp.ae.symm)
  rw [hv,Pulse.Cartesian.gradient_pair]
  exact congrArg (fun z => -⟪val (interior A) w,turnField (interior A) z⟫_ℝ) hd

theorem linear_load {Y : ℝ → H (interior A)} {J : Load (interior A) T}
    {w : ℝ → X (interior A) → ℝ} (h : Domain (interior A) Γ)
    (hg : BodyWall F w J) (hd : DriftLoad Y B)
    (hv : ∀ᵐ t ∂time T, val (interior A) (v t) = recover h (Z t)) :
    ∀ᵐ t ∂time T, LinearLoad (Z t) (F t) (Y t) (w t) ((J + B v : Load (interior A) T) t) := by
  filter_upwards [hg,hd v,hv,Lp.coeFn_add J (B v)] with t ht hr hu he
  intro z
  have hz : curl (interior A) (v t) = Z t := by
    have he : v t = reconstruction h.curl_bijective (Z t) := val_injective h.isOpen hu
    rw [he,curl_reconstruction]
  refine (congrArg (fun d => d z) he).trans ?_
  have he' := hr z
  rw [hz] at he'
  exact (congrArg₂ (·+·) (ht z) he').trans (sub_eq_add_neg _ _).symm

end SingleControl.Cone.Passive
