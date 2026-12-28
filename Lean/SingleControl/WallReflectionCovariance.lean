module
public import SingleControl.WallReflectionMomentum
public import SingleControl.WallReflectionGreen
public import SingleControl.MotionUnique

/-! # Reflection acts on physical trajectories and their weak boundary conditions -/

@[expose] public noncomputable section
namespace SingleControl.Reflection
open LocalizedBoundary LocalizedBoundary.Spatial MeasureTheory Set Filter
open Planar.ArcControl
open scoped InnerProductSpace ContDiff Topology

variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p : Densities c}
  {φ : ℝ → ℝ}


namespace Symmetric
variable {S : Mirror} {ν T : ℝ} {F : ℝ → H Ω} {α : ℝ → ℝ}
variable (h : Symmetric S p φ) (dom : Domain Ω Γ) (hφ : Continuous φ)


/-- Orthogonal action on the velocity at every time and the corresponding
negative scalar action on vorticity. Neither the amplitude nor the two
prescribed trace functions change. -/
def motion (hφ : Continuous φ) (m : Wall.Motion p φ ν T F α) :
    Wall.Motion p φ ν T (fun t => S.velocity (S.preserve dom.isOpen h.maps) (F t)) α where
  U t := S.velocity (S.preserve dom.isOpen h.maps) (m.U t)
  u t := S.pullH1 (S.preserve dom.isOpen h.maps) h.maps (m.u t)
  vort t := S.scalar (S.preserve dom.isOpen h.maps) (m.vort t)
  Dvort i t := S.gradientPull (S.preserve dom.isOpen h.maps) (fun j => m.Dvort j t) i
  continuous := (S.velocity _).continuous.comp_continuousOn m.continuous
  energy := m.energy.continuousLinearMap_comp (S.pullH1 _ _)
  value := by
    intro t ht
    rw [S.pull_value, m.value t ht]
  curl t ht := S.pull_curl _ _ (m.u t) (m.curl t ht)
  curl_continuous := (S.scalar _).continuous.comp_continuousOn m.curl_continuous
  curl_energy a ha i := S.gradientPull_energy _ (D := m.Dvort) (m.curl_energy a ha) i
  momentum := S.momentum _ _ m.momentum
  normal := by
    intro t ht q hq hk
    rw [S.normal_pair _ _ hq,m.normal t ht _ (hq.comp S.act_regular)
      (hk.comp_homeomorph S.spatialMap)]
    exact S.normal_arc h _ hq.continuous
  vorticity := by
    filter_upwards [m.vorticity] with t ht
    intro i q hq hk
    have he (j : Fin 2) := ht j _ (hq.comp S.act_regular) (hk.comp_homeomorph S.spatialMap)
    rw [S.vorticity_inner _ (m.vort t) (fun j => m.Dvort j t) i hq hk,he 0,he 1]
    exact S.vorticity_arc h hφ _ hq.continuous i

include hφ in
theorem covariance (m : Wall.Motion p φ ν T F α)
    (hF : ∀ t, S.velocity (S.preserve dom.isOpen h.maps) (F t) = F t) :
    ∃ r : Wall.Motion p φ ν T F α,
      (∀ t, r.U t = S.velocity (S.preserve dom.isOpen h.maps) (m.U t)) ∧
      ∀ t, r.vort t = S.scalar (S.preserve dom.isOpen h.maps) (m.vort t) := by
  have hr : ∃ r : Wall.Motion p φ ν T
      (fun t => S.velocity (S.preserve dom.isOpen h.maps) (F t)) α,
      (∀ t, r.U t = S.velocity (S.preserve dom.isOpen h.maps) (m.U t)) ∧
      ∀ t, r.vort t = S.scalar (S.preserve dom.isOpen h.maps) (m.vort t) :=
    ⟨h.motion dom hφ m,fun _ => rfl,fun _ => rfl⟩
  rwa [funext hF] at hr

include hφ in
theorem fixed_from_rest (hν : 0 < ν) (m : Wall.Motion p φ ν T 0 α) (h₀ : m.U 0 = 0)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    S.velocity (S.preserve dom.isOpen h.maps) (m.U t) = m.U t := by
  obtain ⟨r,hr,_⟩ := h.covariance dom hφ m (fun _ => map_zero _)
  have hi : r.U 0 = m.U 0 := by rw [hr,h₀,map_zero]
  exact (hr t).symm.trans (r.unique m dom hν MemLp.zero hi ht)


end Symmetric
end SingleControl.Reflection
