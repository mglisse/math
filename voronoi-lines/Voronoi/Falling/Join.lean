import Voronoi.Falling.AtRoots
import Voronoi.Falling.Reported

/-!
# Counting the selected marks
-/

namespace Voronoi.Falling

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z z' x' y' : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {a t h w p g : Finset S.label → ℝ}
variable {f : ℕ → ℕ} {root : Finset S.label → Finset S.label}
open Breadth Paths
variable {tag : Keys S n} {axis : Fin n → R3}

def Grouped (P : Angles χ) (c ε η J : ℝ) (S : Sample R3 χ) :=
  ∃ a t h g, Groups S c ε η J (unitCost η (levels S.n)) a t h g ∧ Windows.Sized P S t g

theorem grouped (V : Motion χ) (P : Angles χ) (p : Setup c ε η J)
    (low : 100*c ≤ (P.atQ 0).δ) : Guard.Bound (χ:=χ) (Grouped P c ε η J) := by
  let R := fun S : Sample R3 χ => ∃ z : Finset S.label → Bool, ∀ i ∈ S.M,
    Roots P c ε η J (S.piece z i) ∨ Borrowers c ε η J (S.piece z i)
  have both : Guard.Bound (χ:=χ) R := (roots V P p low).split (borrowers V P p low) (fun _ q => q)
  refine Plateaus.half both ?_
  rintro S ⟨a,t,h,g,q,size⟩
  obtain ⟨I,r,b,v⟩ := keep q
  let z := fun i => decide (i = r i)
  refine ⟨I,v.inside,b,z,?_⟩
  intro i _
  let U := ((S.within I v.inside).piece z i).M
  have sub : U ⊆ I := fun _ h => (mem_fiber.mp h).1
  have col (j) (m : j ∈ U) : z j = z i := (mem_fiber.mp m).2
  by_cases e : z i = true
  · exact .inl (v.roots sub (fun _ m => of_decide_eq_true ((col _ m).trans e)) low size)
  exact .inr (v.borrowers sub (fun _ m f => e ((col _ m).symm.trans (decide_eq_true f))))

end
end Voronoi.Falling
