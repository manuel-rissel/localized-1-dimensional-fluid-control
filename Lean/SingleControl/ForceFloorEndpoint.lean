module
public import SingleControl.ForceFloorWindow
public import SingleControl.ForceFloorForce
public import SingleControl.InteriorEnergy
public import SingleControl.Evolution

/-! # Identifying the physical endpoints and their terminal free intervals -/

@[expose] public noncomputable section
namespace SingleControl.ForceFloor
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace

variable {Ω Γ : Set Plane} {ν T : ℝ}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)
open Planar.ArcControl
open scoped ContDiff
variable {c : Arcs Ω Γ} {p : Densities c} {φ α : ℝ → ℝ} {F G : ℝ → H Ω}
  {x : H Ω} {s b t : ℝ}

variable {y z : X Ω}

theorem wall_unique (dom : Domain Ω Γ) (hν : 0 < ν) (hT : 0 ≤ T) (hf : MemLp F 2 τ)
    (hy : Wall.Ends p φ ν T x F α y) (hz : Wall.Ends p φ ν T x F α z) : y = z := by
  obtain ⟨m,h₀,h₁⟩ := hy
  obtain ⟨n,g₀,g₁⟩ := hz
  apply val_injective dom.isOpen
  rw [← h₁,← g₁]
  exact motion_unique dom hν (hf.mono_measure (Measure.restrict_mono_set _ Ioo_subset_Icc_self))
    m n (h₀.trans g₀.symm) (right_mem_Icc.mpr hT)

theorem free_exists (dom : Domain Ω Γ) (hν : 0 < ν) (hT : 0 < T)
    (hx : x ∈ Solenoidal Ω) (hf : MemLp F 2 τ) :
    ∃ y, Interior.Solves Ω ν T x F y := by
  obtain ⟨a⟩ := dom.exists_energy_velocity hT hν x hx _ hf
  exact ⟨_,Interior.energy_solution dom hν hf a
    (a.strong_value dom (dom.strong_evolution hν) hf T (right_mem_Ioc.mpr hT)).symm⟩

theorem free_wall (p : Densities c) (φ : ℝ → ℝ)
    (hy : Interior.Solves Ω ν T x F y) : Wall.Ends p φ ν T x F 0 y := by
  obtain ⟨a,ha,_,⟨u,hu⟩,_⟩ := hy
  refine ⟨⟨u.U,u.u,u.ω,u.Dω,u.continuous,u.energy,u.value,u.curl,
    u.curl_continuous,u.curl_energy,u.momentum,?_,?_⟩,?_,?_⟩
  · intro t ht ψ hψ hk
    simpa using (mem_solenoidal_iff Ω _).mp (u.tangent t ht) ψ hψ hk
  · filter_upwards [u.wall] with t ht
    intro i ψ hψ hk
    simpa using ht i ψ hψ hk
  · exact (congrFun hu _).trans a.initial
  · exact (congrFun hu _).trans ha

theorem wall_exists (dom : Domain Ω Γ) (hν : 0 < ν) (hT : 0 < T) (p : Densities c)
    (hx : x ∈ Solenoidal Ω) (hf : MemLp F 2 τ) (ha : Planar.Interior.Pulse T α) :
    ∃ y, Wall.Ends p p.u ν T x F α y := by
  obtain ⟨b,hb,hbt,hs⟩ : ∃ b : ℝ, 0 < b ∧ b < T ∧ tsupport α ⊆ Icc b T := by
    rcases (tsupport α).eq_empty_or_nonempty with h|h
    · exact ⟨T/2,half_pos hT,half_lt_self hT,by simp [h]⟩
    obtain ⟨b,hb,hmin⟩ := ha.compact.exists_isLeast h
    exact ⟨b,(ha.support hb).1,(ha.support hb).2,fun _ ht => ⟨hmin ht,(ha.support ht).2.le⟩⟩
  obtain ⟨r,hr⟩ := nonempty_Ioo.mpr c.pos
  obtain ⟨U,hU⟩ := Wall.continuous_endpoints p (Inlet.inlet_trace p)
    ⟨r,(p.in_pos _ hr).ne'⟩ dom hν hb hbt hx hf (fun _ : Unit => α)
    (fun _ => ha.smooth) (fun _ => hs) (ha.smooth.continuous.comp continuous_snd)
    ((ha.smooth.continuous_deriv (by simp)).comp continuous_snd)
  exact ⟨_,hU ()⟩

theorem free_end_path (dom : Domain Ω Γ) (hν : 0 < ν) (hT : 0 < T) (hf : MemLp F 2 τ)
    {w : X Ω} (h : Wall.Ends p φ ν T (val Ω w) F 0 y) :
    ∃ a : EnergyVelocity Ω ν T (val Ω w) F, ∃ q : CurlPath a, q.z T = curl Ω y := by
  obtain ⟨z,hz⟩ := free_exists dom hν hT (val_mem Ω w) hf
  have he := wall_unique dom hν hT.le hf h (free_wall p φ hz)
  subst z
  obtain ⟨a,ha,_⟩ := hz
  obtain ⟨q⟩ := dom.strong_evolution hν _ hT w _ hf a
  exact ⟨a,q,(q.value T (right_mem_Icc.mpr hT.le) y ha.symm).symm⟩

theorem common_prefix (dom : Domain Ω Γ) (hν : 0 < ν) (hf : MemLp F 2 τ)
    (m : Wall.Motion p φ ν T F α) (n : Wall.Motion p φ ν T G α)
    (h₀ : n.U 0 = m.U 0) (hs : s ∈ Icc 0 T)
    (he : EqOn F G (Icc 0 s)) : n.U s = m.U s := by
  have hb : 0+s ≤ T := by simpa using hs.2
  obtain ⟨u,hu⟩ := window (G := F) (β := α) m le_rfl hs.1 hb
    (fun _ _ => by rw [zero_add]) (fun _ _ => by rw [zero_add])
  obtain ⟨v,hv⟩ := window (G := F) (β := α) n le_rfl hs.1 hb
    (fun _ ht => by rw [zero_add]; exact he ht) (fun _ _ => by rw [zero_add])
  have h := motion_unique dom hν
    (hf.mono_measure (Measure.restrict_mono_set _
      (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right hs.2)))) v u (by simp only [hv,hu,zero_add,h₀])
    (right_mem_Icc.mpr hs.1)
  simpa only [hv,hu,zero_add] using h

theorem terminal_path (dom : Domain Ω Γ) (hν : 0 < ν) (hf : MemLp F 2 τ)
    (m : Wall.Motion p φ ν T F α) (hy : m.U T = val Ω y)
    {δ : ℝ} (hs : 0 ≤ s) (hδ : 0 < δ) (ht : s+δ = T)
    (ha : ∀ t, s ≤ t → α t = 0) {w : X Ω} (hw : m.U s = val Ω w) :
    ∃ a : EnergyVelocity Ω ν δ (val Ω w) (move s F), ∃ q : CurlPath a, q.z δ = curl Ω y := by
  obtain ⟨n,hn⟩ := window (G := move s F) (β := 0) m hs hδ.le ht.le (fun _ _ => rfl)
    (fun _ h => (ha _ (le_add_of_nonneg_right h.1)).symm)
  apply free_end_path (p := p) (φ := φ) dom hν hδ (move_mem hs hδ.le ht hf)
  exact ⟨n,by simp only [hn,add_zero,hw],by simp only [hn,ht,hy]⟩

theorem strong_start (m : Wall.Motion p φ ν T F α) (hs : s ∈ Ioc 0 T) (ha : α s = 0) :
    ∃ w : X Ω, m.U s = val Ω w ∧ curl Ω w = m.vort s := by
  have hv := m.value s hs
  have ht : (m.u s).val 0 ∈ Solenoidal Ω := by
    rw [hv,mem_solenoidal_iff]
    intro ψ hψ hk
    simp [m.normal _ (Ioc_subset_Icc_self hs) ψ hψ hk,ha]
  exact ⟨⟨(m.u s).val,(m.u s).property,ht⟩,hv.symm,(isCurl_iff _ _).mp (m.curl _ hs)⟩

end SingleControl.ForceFloor
