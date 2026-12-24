import Voronoi.Tilted.Residual

/-!
# Combining three tests on disjoint families
-/

namespace Voronoi.Tilted

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V Q W : R3} {d c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {a t : Finset S.label → ℝ}
open Breadth Paths
open Precision
variable {b₀' : Finset S.label → ℕ} {r₀ s₀ : ℕ} {T₀ U₀ : Finset S.label}
open ShortPairs Powers
variable {b : Finset S.label → ℕ}

def Last (n : ℕ) (c J : ℝ) (S : Sample R3 χ) := Residual n S ∧ ∃ a t, Paths.Group S c J a t

def Parts (n : ℕ) (c J : ℝ) (S : Sample R3 χ) :=
  Soft.Eligible 4 S ∨ Reduced (2*n+100) S ∨ Last n c J S

theorem partition (v : Flight.Framed (Rule n) c J S) :
    ∃ (β : Type) (z : Finset S.label → β), (S.M.image z).card ≤ 4 ∧
      ∀ i ∈ S.M, Parts n c J (S.piece z i) := by
  obtain ⟨h,a,t,U,p,_⟩ := v
  let z := fun i => (decide (Soft.Large S 4 i),decide (Enough n S i))
  refine ⟨Kind,z,(card_le_univ _).trans (by decide : Fintype.card Kind ≤ 4),?_⟩
  intro i _
  let T := S.piece z i
  have sub : T.M ⊆ S.M := fun _ h => (mem_fiber.mp h).1
  have large (j) (mj : j ∈ T.M) : Soft.Large S 4 j ↔ Soft.Large S 4 i := by
    have e : decide (Soft.Large S 4 j) = decide (Soft.Large S 4 i) :=
      congrArg Prod.fst (mem_fiber.mp mj).2
    exact ⟨fun h => of_decide_eq_true (e.symm.trans (decide_eq_true h)),
      fun h => of_decide_eq_true (e.trans (decide_eq_true h))⟩
  have enough (j) (mj : j ∈ T.M) : Enough n S j ↔ Enough n S i := by
    have e : decide (Enough n S j) = decide (Enough n S i) :=
      congrArg Prod.snd (mem_fiber.mp mj).2
    exact ⟨fun h => of_decide_eq_true (e.symm.trans (decide_eq_true h)),
      fun h => of_decide_eq_true (e.trans (decide_eq_true h))⟩
  by_cases b : Soft.Large S 4 i
  · left
    intro j mj
    exact ⟨(large _ mj).mpr b,fun e => False.elim (by have := (h j (sub mj)).1; omega)⟩
  right
  by_cases d : Enough n S i
  · left
    intro j mj
    exact ⟨(h j (sub mj)).1,fun x y l => (enough _ mj).mpr d x y
      ⟨sub l.mem,l.left,l.right,l.ne⟩⟩
  refine .inr ⟨⟨h.sub sub,fun j mj => ⟨mt (large j mj).mp b,?_⟩⟩,a,t,p.sub sub⟩
  intro yes
  apply d
  apply (enough _ mj).mp
  intro x y g w
  exact yes x y ⟨mj,g.left,g.right,g.ne⟩ w

end
end Voronoi.Tilted
