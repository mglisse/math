import Voronoi.Early.Returns

/-!
# Collecting the edges charged to individual blocks
-/

namespace Voronoi.Early

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder Breadth Paths Copies SpatialTree TwoScales
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {S : Sample R3 χ} {i : Finset S.label} {x y u v z : S.label}
variable {O : R3} {L R a b : ℝ} {D n q k m h B : ℕ}
variable {X : Finset R3} {f : SpatialTree.Levels X} {P Q : Node f} {w : Node f → ℕ}
variable {F G : S.label → S.label → Prop} {V : Motion χ}
variable {U : Finset S.label → ℝ} {l : Finset S.label → S.label → S.label → ℝ}
variable {good : Finset S.label → S.label → S.label → Prop}

variable {r : Rows S f U l good F n} {s : Rows S f U l good G m}

variable {t : Fin m → Fin k → Fin n} {d : Annuli m (ratio 32 R)}

theorem split (a : Price id (fun x _ => x) (Free r O t) h)
    (b : ∀ j, Price id (fun x _ => x) (Stuck r O t j) B) :
    Price id (fun x _ => x) F (h+B*(2*m)) := by
  have v : Price id (fun x _ => x) (fun x y => ∃ j, Stuck r O t j x y) (B*(2*m)) :=
    Price.finite _ (Fintype.card_fin m).le (fun _ _ g => g) b
  refine (a.union v).mono ?_
  intro x y g
  by_cases e : ∃ j, Stuck r O t j x y
  · exact Or.inr e
  exact Or.inl ⟨g,e⟩

theorem select (bands : Bands r O d t) (p : 1 ≤ R) :
    ∃ a : Rows S f U l good (Free r O t) m,
      Table S O (Free r O t) l (marks a) 32 R d ∧ ∀ j e, ¬ (a j e).stays O := by
  choose i s using fun j => fun e : Edge (Free r O t) => escaped e j
  have sub : Less (Free r O t) F := fun _ _ g => g.1
  let a := take r sub (fun j e => t j (i j e))
  exact ⟨a,record p (fun j e => bands j (i j e) (cast sub e)),s⟩

end
end Voronoi.Early
