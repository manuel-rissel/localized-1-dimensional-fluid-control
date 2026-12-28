module
public import SingleControl.Theorems.PrimalTorusFrame
public import SingleControl.Theorems.PrimalTorusLens
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Local saturation of the three vortices via the overlap calculation -/

@[expose] public noncomputable section
namespace SingleControl.Theorems.PrimalTorus
open Set FlowAnalysis ControlFoundations SingleControl.PeriodicExtra
open Planar.Interior Planar.Dependency Planar.TorusCriterion
open Planar.FourierControl hiding disk
open RealSmoothSobolev (SmoothField realize)
open Planar.Interior.Shifts (disk)
open Planar.Interior.TwoDisk (relocate)
open Planar.Overlap (vortex)
open LocalTorusForcing (toTorus)
local notation "P" => ℝ × ℝ
local notation "χ" => Complex.equivRealProdCLM
local notation "Frame" => ℂ ≃ₗᵢ[ℝ] ℂ
attribute [local irreducible] TorusSobolev.HasOrder

variable {z : P} {a : ℝ}

private theorem remove_factor {u : P → P} {p x : P} {d : ℝ}
    (E : Submodule ℝ (P → P)) (hd : d ≠ 0)
    (h : relocate p x (d • u) - d • u ∈ E) :
    relocate p x u - u ∈ E := by
  change d • relocate p x u - d • u ∈ E at h
  rw [← smul_sub] at h
  simpa only [smul_smul,inv_mul_cancel₀ hd,one_smul] using E.smul_mem d⁻¹ h

/-- In either orientation, the two rotations move the seed through the
patch. Removing the sign leaves exactly the circular vortex differences. -/
theorem seed_differences (e : Frame) (ha : 0 < a) (ho : Flat (disk z (3*a)))
    {E : Submodule ℝ H1} (hc : IsClosed (E : Set H1)) (hr : Returns E)
    (hw : realize 1 (wrap (chart_support e z ha)) ∈ E) :
    ∃ p, disk p (4*(a/20/4)) ⊆ disk z (3*a) ∧
      ∀ x ∈ disk p (3*(a/20/4)),
        relocate p x (vortex (a/1000) p) - vortex (a/1000) p ∈ chartSpace (disk z (3*a)) E := by
  obtain ⟨_,_,h⟩ := (SingleControl.Disk.periodic ha).toArrangement
  obtain ⟨_,_,g⟩ := arrange e (by positivity) h
  have hm := (ho.rep (chart_support e z ha)).mem.mpr hw
  change moveChart z (push e (cellOuter a + cellMiddle a + seed a)) ∈ _ at hm
  rw [push_add,push_add] at hm
  have ht := g.shifted (z := z) Subset.rfl (chart_rotates ho hc hr) hm
  obtain ⟨d,hd,he⟩ := seed_in_frame e z a
  rw [he] at ht
  exact ⟨z+χ (e (Planar.Centres.p a)),move_disk (z := z) g.chart Subset.rfl,
    fun x hx => remove_factor _ hd (ht x hx)⟩

theorem saturates (e : Frame) (ha : 0 < a) (ho : Flat (disk z (3*a))) :
    LocallySaturating (spanFamily (fun _ : Unit => wrap (chart_support e z ha))) := by
  let H := spanFamily (fun _ : Unit => wrap (chart_support e z ha))
  obtain ⟨hle,hc,hr⟩ := generated_admissible H
  have hH := phase_span (g := fun _ : Unit => wrap (chart_support e z ha))
    (fun _ => wrap_sol _) (fun _ => wrap_mean _)
  have hm := mixed_of_returns hc hr (generated_mean hH)
  have hw : wrap (chart_support e z ha) ∈ H := Submodule.subset_span ⟨(),rfl⟩
  obtain ⟨p,hD,ht⟩ := seed_differences e ha ho hc hr (hle hw)
  let r := a/160
  let d := min (a/20/4-r) (1/4)
  have hr' : r < a/20/4 := by unfold r; linarith
  have hd : 0 < d := lt_min (sub_pos.mpr hr') (by norm_num)
  refine ⟨p,d,hd,by linarith [show d ≤ 1/4 from min_le_right _ _],?_⟩
  intro u hu hU
  have hh := TwoDisk.subdisk_same (c := p) hd (show d ≤ a/20/4-r from min_le_left _ _)
  exact quadratic ho le_rfl hc hm (by positivity : 0 < a/1000) (by unfold r; linarith)
    hr' hD ht hu (hU.trans (image_mono hh))

end SingleControl.Theorems.PrimalTorus
