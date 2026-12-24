import Voronoi.Hulls.Count
import Voronoi.Paths.Count

/-!
# A common cost for exact marks on any subfamily of the labels
-/

namespace Voronoi.Agreement

theorem steps_mono (r : ℕ) : Monotone (steps r) := by
  induction r with
  | zero => exact fun _ _ h => h
  | succ r ih => exact fun _ _ h => ih (Nat.succ_le_succ (Nat.log_mono_right h))

theorem Bound.cover {j : ℕ} {f : ℕ → ℕ} (a : Bound j f) :
    ∃ g, Bound j g ∧ ∀ {m n}, m ≤ n → f m ≤ g n := by
  obtain ⟨k,h⟩ := a.power_bound
  exact ⟨_,((Bound.step j).add (.const 2)).pow k,fun l =>
    (h _).trans (Nat.pow_le_pow_left (Nat.add_le_add_right (steps_mono j l) _) _)⟩

end Voronoi.Agreement

namespace Voronoi.Subsets

open Finset Exponent Exponent.Count Nearest Budget Orders Short
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {α β : Type} [Fintype α] [LinearOrder α]
variable {S : Sample R3 χ} {i j T U : Finset S.label} {x y : S.label}
variable {W : Finset (Finset S.label)} {F : Finset (Fin (S.k+2))}
variable {k n b D C K L : ℕ} {u v : ℕ → ℕ} {c : β}
variable {X Y Z : R3} {d h r : ℝ}

/-- A condition depending on a common parameter and the individual mark. -/
abbrev Test (β : Type) := ∀ {α : Type}, β → (α → Site R3) → Finset α → R3 → Prop

def Valid (P : Test β) (S : Sample R3 χ) := ∃ c, ∀ i ∈ S.M, P c S.L i (S.X i)

def ExactCount (P : Test β) (u : ℕ → ℕ) :=
  ∀ {α : Type} [Fintype α] [LinearOrder α], 1 ≤ Fintype.card α →
    ∀ n : ℕ, Fintype.card α ≤ n → ∀ (L : α → Site R3), Skew L →
    ∀ k : ℕ, 1 ≤ k → k ≤ 2 → ∀ (c : β) (A : Finset (Finset α)),
    (∀ i ∈ A, i.card = k+2 ∧ ∃ X, Exact L i X ∧ P c L i X) →
      A.card ≤ (support A).card * u (levels n)

theorem exact_count_at {j₀ : ℕ} {P : Test β} (b : Guard.Bound (χ:=none) (Valid P) (Agreement.Bound j₀)) :
    ∃ u, Agreement.Bound j₀ u ∧ ExactCount P u := by
  obtain ⟨f,p,t⟩ := b
  obtain ⟨g,s,v⟩ := ((Agreement.Bound.const 256).mul p).cover
  refine ⟨g,s,?_⟩
  intro α _ _ pos n sm L sk k pk cap c A h
  let Q := fun i X (_ : ℝ) => P c L i X
  have choose (i) (m : i ∈ A) :
      i.card = k+2 ∧ ∃ X r d, Mark L i X r d ∧ Q i X d := by
    obtain ⟨l,X,u,w⟩ := h _ m
    have e : Leads none L i X := u
    obtain ⟨r,z,m⟩ := e.mark (fun _ _ _ _ ne => sk.feet ne X) (by omega)
    exact ⟨l,X,r,z,m,w⟩
  obtain ⟨U,sub,many,s,w⟩ := color_marks sk cap choose
  let S : Sample R3 := ⟨α,pos,L,sk,k,pk,cap,U,s⟩
  have u := card_le_card (support_mono sub)
  have size := (t S ⟨c,w⟩).trans (Nat.mul_le_mul_right _ u)
  have l : levels S.n ≤ levels n :=
    Nat.add_le_add_right (Nat.log_mono_right (Nat.pow_le_pow_left sm _)) _
  have fee := v l
  exact many.trans ((Nat.mul_le_mul_left 256 size).trans
    (le_trans (le_of_eq (show 256*((support A).card*f (levels S.n)) =
      (support A).card*(256*f (levels S.n)) by ring)) (Nat.mul_le_mul_left _ fee)))

theorem exact_count {P : Test β} (b : Guard.Bound (χ:=none) (Valid P)) :
    ∃ u, Repetition.Small u ∧ ExactCount P u := by
  obtain ⟨f,s,y⟩ := b
  obtain ⟨u,p,t⟩ := exact_count_at (P:=P) ⟨f,s.iterated,y⟩
  exact ⟨u,p.small,t⟩

end
end Voronoi.Subsets
