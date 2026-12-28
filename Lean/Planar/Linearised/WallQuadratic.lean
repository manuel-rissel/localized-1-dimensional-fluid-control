module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.Linearised.WallQuadraticProjection
public import Planar.Linearised.WallStress

/-! # Polarization and differentiation of projected convection in the fluid

We start with the actual row divergence of the symmetric tensor. Its
quadratic expansion holds before projection and does not require the
extensions to be divergence-free outside the fluid. Projection and
restriction to each completed Sobolev order preserve that polynomial.
-/

@[expose] public noncomputable section
namespace Planar.Linearised.Wall.Quadratic

open Set MeasureTheory LocalizedBoundary FlowAnalysis
open LocalizedBoundary.Spatial (Plane)
open PhysicalStress (Entry divergence transport directional stressDivergence mixedStress)
open GlobalVectorCalculus (planarCurl planarCurl_contDiff)
open scoped ContDiff

variable {Ω Γ : Set Plane} (dom : Domain Ω Γ) {u v : Plane → Plane}
set_option maxHeartbeats 600000

def tensor (u : Plane → Plane) : Entry → Plane → ℝ
  | .nn => fun x => (u x).1 * (u x).1
  | .ne => fun x => (u x).1 * (u x).2
  | .ee => fun x => (u x).2 * (u x).2

theorem tensor_smooth (hu : ContDiff ℝ ∞ u) (e : Entry) : ContDiff ℝ ∞ (tensor u e) := by
  cases e with
  | nn => exact hu.fst.mul hu.fst
  | ne => exact hu.fst.mul hu.snd
  | ee => exact hu.snd.mul hu.snd

theorem raw_smooth (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (stressDivergence (tensor u)) :=
  PhysicalStress.stressDivergence_contDiff (tensor_smooth hu)

private theorem stress_add {T U : Entry → Plane → ℝ}
    (hT : ∀ e, ContDiff ℝ ∞ (T e)) (hU : ∀ e, ContDiff ℝ ∞ (U e)) :
    stressDivergence (fun e x => T e x + U e x) =
      fun x => stressDivergence T x + stressDivergence U x := by
  funext x
  have h (e : Entry) := PhysicalStress.directional_add
    ((hT e).differentiable (by simp) x) ((hU e).differentiable (by simp) x)
  ext <;> simp only [stressDivergence,h,Prod.fst_add,Prod.snd_add] <;> ring

private theorem stress_smul {T : Entry → Plane → ℝ} (hT : ∀ e, ContDiff ℝ ∞ (T e)) (a : ℝ) :
    stressDivergence (fun e x => a * T e x) = fun x => a • stressDivergence T x := by
  funext x
  ext <;> simp only [stressDivergence, VortexTransport.directional_const_mul (hT _),
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul,mul_add]

theorem tensor_expansion (u v : Plane → Plane) (a : ℝ) :
    tensor (fun x => u x + a • v x) =
      fun e x => tensor u e x + a * mixedStress u v e x + a^2 * tensor v e x := by
  funext e x
  cases e <;> simp only [tensor,mixedStress,LensRotation.mixedEntry,
    Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring

theorem stress_expansion (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (a : ℝ) :
    stressDivergence (tensor (fun x => u x + a • v x)) =
      fun x => stressDivergence (tensor u) x + a • stressDivergence (mixedStress u v) x +
        a^2 • stressDivergence (tensor v) x := by
  have hm := VortexTransport.mixedStress_contDiff hu hv
  have ha (e : Entry) : ContDiff ℝ ∞ (fun x => a * mixedStress u v e x) :=
    contDiff_const.mul (hm e)
  have hb (e : Entry) : ContDiff ℝ ∞ (fun x => a^2 * tensor v e x) :=
    contDiff_const.mul (tensor_smooth hv e)
  rw [tensor_expansion, stress_add (fun e => (tensor_smooth hu e).add (ha e)) hb,
    stress_add (tensor_smooth hu) ha, stress_smul hm, stress_smul (tensor_smooth hv)]

theorem tensor_transport (hu : ContDiff ℝ ∞ u) (x : Plane) (hd : divergence u x = 0) :
    stressDivergence (tensor u) x = transport u u x := by
  have he : mixedStress u u = fun e x => tensor u e x + tensor u e x := by
    funext e y
    cases e <;> rfl
  have h := PhysicalStress.mixedStress_divergence_of_solenoidal
    (hu.differentiable (by simp) x) (hu.differentiable (by simp) x) hd hd
  rw [he,stress_add (tensor_smooth hu) (tensor_smooth hu)] at h
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  simp only [Prod.fst_add, Prod.snd_add] at h₁ h₂
  exact Prod.ext (by linarith) (by linarith)

def convection (m : ℕ) (hu : ContDiff ℝ ∞ u) : Pair dom m :=
  leray dom m (jets dom m (raw_smooth hu))

def linearized (m : ℕ) (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) : Pair dom m :=
  leray dom m (jets dom m (stress_smooth hu hv))

theorem realize_convection (m : ℕ) (hu : ContDiff ℝ ∞ u) :
    realize dom m (convection dom m hu) =
      project Ω (realize dom m (jets dom m (raw_smooth hu))) :=
  realize_leray dom m _

theorem realize_linearized (m : ℕ) (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) :
    realize dom m (linearized dom m hu hv) =
      project Ω (realize dom m (jets dom m (stress_smooth hu hv))) :=
  realize_leray dom m _

private theorem jets_congr (m : ℕ) (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (he : u = v) : jets dom m hu = jets dom m hv := by
  subst v
  rfl

private theorem jets_add (m : ℕ) (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) :
    jets dom m (hu.add hv) = jets dom m hu + jets dom m hv := by
  let a : Sobolev.Smooth := ⟨fun x => (u x).1,hu.fst⟩
  let b : Sobolev.Smooth := ⟨fun x => (u x).2,hu.snd⟩
  let c : Sobolev.Smooth := ⟨fun x => (v x).1,hv.fst⟩
  let d : Sobolev.Smooth := ⟨fun x => (v x).2,hv.snd⟩
  have h₁ := (Sobolev.ofSmooth dom m).map_add a c
  have h₂ := (Sobolev.ofSmooth dom m).map_add b d
  exact Prod.ext h₁ h₂

private theorem jets_smul (m : ℕ) (hu : ContDiff ℝ ∞ u) (a : ℝ) :
    jets dom m (contDiff_const (c := a) |>.fun_smul hu) = a • jets dom m hu := by
  let c : Sobolev.Smooth := ⟨fun x => (u x).1,hu.fst⟩
  let d : Sobolev.Smooth := ⟨fun x => (u x).2,hu.snd⟩
  have h₁ := (Sobolev.ofSmooth dom m).map_smul a c
  have h₂ := (Sobolev.ofSmooth dom m).map_smul a d
  exact Prod.ext h₁ h₂

theorem expansion (m : ℕ) (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (a : ℝ) :
    convection dom m (hu.add ((contDiff_const (c := a)).fun_smul hv)) =
      convection dom m hu + a • linearized dom m hu hv + a^2 • convection dom m hv := by
  have h₁ := (contDiff_const (c := a)).fun_smul (stress_smooth hu hv)
  have h₂ := (contDiff_const (c := a^2)).fun_smul (raw_smooth hv)
  have h₃ := jets_congr dom m (raw_smooth (hu.add ((contDiff_const (c := a)).fun_smul hv)))
    (((raw_smooth hu).add h₁).add h₂) (stress_expansion hu hv a)
  have h₄ := (jets_add dom m (raw_smooth hu) h₁).trans
    (congrArg (jets dom m (raw_smooth hu) + ·) (jets_smul dom m (stress_smooth hu hv) a))
  have h₅ := (h₃.trans (jets_add dom m ((raw_smooth hu).add h₁) h₂)).trans
    (congrArg₂ (· + ·) h₄ (jets_smul dom m (raw_smooth hv) (a^2)))
  exact (congrArg (leray dom m) h₅).trans (by rw [map_add,map_add,map_smul,map_smul]; rfl)

theorem polarization (m : ℕ) (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) :
    linearized dom m hu hv = convection dom m (hu.add hv) -
      convection dom m hu - convection dom m hv := by
  have h := expansion dom m hu hv 1
  simp only [one_smul, one_pow] at h
  rw [h]
  abel

/-- The derivative in every completed order is the orthogonal projection
of the actual divergence of the mixed stress. -/
theorem convection_first_variation (m : ℕ) (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) :
    HasDerivAt (fun a : ℝ => convection dom m (hu.add
      ((contDiff_const (c := a)).fun_smul hv))) (linearized dom m hu hv) 0 := by
  rw [funext (expansion dom m hu hv)]
  have h := (((hasDerivAt_id' (0:ℝ)).smul_const (linearized dom m hu hv)).const_add
    (convection dom m hu)).add
    (((hasDerivAt_id' (0:ℝ)).pow 2).smul_const (convection dom m hv))
  simpa [Pi.add_def] using h

end Planar.Linearised.Wall.Quadratic
