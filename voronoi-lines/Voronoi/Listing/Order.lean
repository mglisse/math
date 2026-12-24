import Voronoi.Heavy.Forest

/-!
# Listing the nodes of a finite forest in depth-first order
-/

namespace Voronoi.Listing

open Finset Heavy Timeline Repetition
open scoped Classical
noncomputable section

variable {α γ κ : Type} [Fintype α] [Fintype γ] [PartialOrder γ]
variable {v w s t : γ} {A : Finset γ} {x y : α} {e : α × α}
variable {E : γ → Finset (α × α)} {V : γ → Finset α}
variable {U : Finset κ} {p : κ → α × α} {L : κ → Finset γ}
variable {b h D : ℕ} {f : γ → ℕ}

/-- All descendants of a vertex form a block, with the vertex first. -/
structure Blocks (A : Finset γ) (f : γ → ℕ) : Prop where
  mono : ∀ ⦃u v⦄, u ∈ A → v ∈ A → u ≤ v → f u ≤ f v
  between : ∀ ⦃u v w⦄, u ∈ A → v ∈ A → w ∈ A →
    u ≤ w → f u ≤ f v → f v ≤ f w → u ≤ v

omit [Fintype γ] in
/-- Insert a maximal vertex immediately after its last ancestor,
or at the beginning if there is no ancestor left. -/
theorem listing (τ : Forest γ) (A : Finset γ) : ∃ f, Blocks A f := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    rcases A.eq_empty_or_nonempty with rfl|ne
    · exact ⟨fun _ => 0,by constructor <;> simp⟩
    obtain ⟨a,ma,m⟩ := exists_maximal ne
    let B := A.erase a
    obtain ⟨r,o⟩ := ih B (erase_ssubset ma)
    let T := B.filter (· ≤ a)
    let j := T.sup fun v => r v + 1
    let f := fun v => if v = a then 2*j else 2*r v + 1
    have old {u} (u₀ : u ∈ A) (u₁ : u ≠ a) : u ∈ B := mem_erase.mpr ⟨u₁,u₀⟩
    have val {u} (hu : u ∈ B) : f u = 2*r u + 1 := if_neg (mem_erase.mp hu).1
    have fv : f a = 2*j := if_pos rfl
    have cmp {u v} (hu : u ∈ B) (hv : v ∈ B) : f u ≤ f v ↔ r u ≤ r v := by
      rw [val hu,val hv]
      omega
    have above {u} (hu : u ∈ B) (q : u ≤ a) : f u ≤ f a := by
      have g : r u + 1 ≤ j := le_sup (f:=fun v => r v + 1) (show u ∈ T from
        mem_filter.mpr ⟨hu,q⟩)
      rw [val hu,fv]
      omega
    have last {v} (hv : v ∈ B) (g : f v ≤ f a) :
        ∃ t ∈ B, t ≤ a ∧ f v ≤ f t ∧ f t ≤ f a := by
      rw [val hv,fv] at g
      have n : T.Nonempty := by
        by_contra! h
        have d : j = 0 := by simp [j,h]
        omega
      obtain ⟨t,mt,eq⟩ := exists_mem_eq_sup T n (fun v => r v + 1)
      obtain ⟨h,k⟩ := mem_filter.mp mt
      change j = r t + 1 at eq
      refine ⟨t,h,k,?_,above h k⟩
      rw [val hv,val h]
      omega
    refine ⟨f,?_,?_⟩
    · intro u v hu hv q
      by_cases x : u = a
      · subst u
        exact le_of_eq (congrArg f (le_antisymm q (m hv q)))
      by_cases y : v = a
      · subst v
        exact above (old hu x) q
      exact (cmp (old hu x) (old hv y)).mpr (o.mono (old hu x) (old hv y) q)
    intro u v w hu hv hw q l z
    by_cases x : u = a
    · subst u
      rw [le_antisymm (m hw q) q] at z
      by_cases y : v = a
      · exact y.ge
      rw [fv,val (old hv y)] at l
      rw [fv,val (old hv y)] at z
      omega
    have i := old hu x
    by_cases y : v = a
    · subst v
      by_cases k : w = a
      · exact k ▸ q
      have j₀ := old hw k
      obtain ⟨t,t₀,b,d,g⟩ := last i l
      exact (o.between i t₀ j₀ q ((cmp i t₀).mp d)
        ((cmp t₀ j₀).mp (g.trans z))).trans b
    have v₀ := old hv y
    by_cases k : w = a
    · subst w
      obtain ⟨t,t₀,b,d,_⟩ := last v₀ z
      have r₀ := (cmp i t₀).mp (l.trans d)
      have s : u ≤ t := (τ q b).elim id (fun e => by
        have e₀ := (o.mono t₀ i e).antisymm r₀
        exact o.between i t₀ i le_rfl e₀.ge e₀.le)
      exact o.between i v₀ t₀ s ((cmp i v₀).mp l) ((cmp v₀ t₀).mp d)
    have w₀ := old hw k
    exact o.between i v₀ w₀ q ((cmp i v₀).mp l) ((cmp v₀ w₀).mp z)

end
end Voronoi.Listing
