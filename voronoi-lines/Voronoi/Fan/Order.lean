import Voronoi.Fan.Pivot

/-!
# One perturbation for all the designated pivots
-/

namespace Voronoi.Fan

open Finset Exponent Exponent.Nearest Arbitrary Set Filter
open scoped Classical Topology
noncomputable section

variable {α : Type} {L B : α → Site R3} {S T U V : Finset α}
variable {i j k l : α} {x y z p v w e : R3} {t r s : ℝ} {a b d m n G : ℕ}

variable [Fintype α] {β γ : Type} [LinearOrder γ]

/-- Every event has a pivot, a set of relevant labels, an initial condition
and an open target. Process the events at the first one of their labels. -/
theorem simultaneous {E : Finset β} {ρ : α → γ} {i : β → α} {T : β → Finset α}
    {Ready Done : β → (α → Site R3) → Prop}
    (order : Function.Injective ρ)
    (first : ∀ a ∈ E, ∀ j ∈ T a, ρ (i a) ≤ ρ j)
    (keep : ∀ a ∈ E, ∀ M, Ready a M → ∀ j ∉ T a,
      ∀ᶠ t in 𝓝[>] (0:ℝ), Ready a (travel M (one j w) t))
    (hit : ∀ a ∈ E, ∀ M, Ready a M → ∀ᶠ t in 𝓝[>] (0:ℝ),
      ∀ᶠ B in 𝓝 (travel M (one (i a) w) t), Done a B)
    (start : ∀ a ∈ E, Ready a L)
    {P : (α → Site R3) → Prop} (prev : ∀ᶠ B in 𝓝 L, P B) :
    ∃ B, Generic B ∧ P B ∧ ∀ a ∈ E, Done a B := by
  induction E using Finset.strongInductionOn generalizing L P with
  | _ E ih =>
    by_cases ne : E.Nonempty
    · obtain ⟨a,ma,low⟩ := E.exists_min_image (fun b => ρ (i b)) ne
      let F := E.filter (fun b => i b ≠ i a)
      have sub : F ⊂ E := filter_ssubset.mpr ⟨a,ma,by simp⟩
      let M (t : ℝ) := travel L (one (i a) w) t
      have all : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ b ∈ E, (i b ≠ i a → Ready b (M t)) ∧
          (i b = i a → ∀ᶠ B in 𝓝 (M t), Done b B) := by
        refine E.eventually_all.mpr fun b mb => ?_
        by_cases eq : i b = i a
        · have g := hit b mb _ (start b mb)
          rw [eq] at g
          exact g.mono fun _ h => ⟨fun d => (d eq).elim,fun _ => h⟩
        · have out : i a ∉ T b := fun m => eq (order ((first b mb _ m).antisymm (low b mb)))
          exact (keep b mb _ (start b mb) _ out).mono fun _ f =>
            ⟨fun _ => f,fun d => (eq d).elim⟩
      obtain ⟨t,tasks,u⟩ := (all.and
        ((travel_near L (one (i a) w)).eventually prev.eventually_nhds)).exists
      have d : ∀ᶠ B in 𝓝 (M t), P B ∧ ∀ b ∈ E, i b = i a → Done b B := by
        refine u.and (E.eventually_all.mpr fun b mb => ?_)
        by_cases eq : i b = i a
        · exact ((tasks _ mb).2 eq).mono fun _ g _ => g
        · exact Eventually.of_forall fun _ f => (eq f).elim
      obtain ⟨B,g,⟨pay,done⟩,rest⟩ := ih F sub (fun b m => first b (sub.1 m))
        (fun b m => keep b (sub.1 m)) (fun b m => hit b (sub.1 m))
        (fun b m => (tasks b (sub.1 m)).1 (mem_filter.mp m).2) d
      refine ⟨B,g,pay,fun b m => ?_⟩
      by_cases eq : i b = i a
      · exact done b m eq
      · exact rest b (mem_filter.mpr ⟨m,eq⟩)
    · obtain ⟨B,p,g⟩ := mem_closure_iff_nhds.mp (generic_dense L) _ prev
      exact ⟨B,g,p,fun a m => (ne ⟨a,m⟩).elim⟩

end
end Voronoi.Fan
