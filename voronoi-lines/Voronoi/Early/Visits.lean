import Voronoi.Early.Endpoints

/-!
# Rows of visits indexed by the edges of a relation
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

abbrev Edge {α : Type} (F : α → α → Prop) := {e : α × α // F e.1 e.2}

abbrev Rows (S : Sample R3 χ) {X : Finset R3} (f : SpatialTree.Levels X)
    (U : Finset S.label → ℝ) (l : Finset S.label → S.label → S.label → ℝ)
    (good : Finset S.label → S.label → S.label → Prop)
    (F : S.label → S.label → Prop) (n : ℕ) :=
  Fin n → ∀ e : Edge F, Visit S f U l good e.val.1 e.val.2

def Ordered (w : Node f → ℕ) (r : Rows S f U l good F n) :=
  ∀ i j, i < j → ∀ e p, w (r i e).base < w (r j p).top

abbrev Less {α : Type} (G F : α → α → Prop) := ∀ ⦃x y⦄, G x y → F x y

def cast {α : Type} {G F : α → α → Prop} (sub : Less G F) (e : Edge G) : Edge F :=
  ⟨e.val,sub e.property⟩

def take (r : Rows S f U l good F n) (sub : Less G F) (t : Fin m → Edge G → Fin n) :
    Rows S f U l good G m := fun j e => r (t j e) (cast sub e)

theorem ordered (o : Branches.Traversal w) {r : Rows S f U l good F n} (u : Ordered w r) :
    Strips.Ordered w (fun j (z : Edge F × Bool) => (r j z.1).cell z.2) :=
  fun i j h x y => (o.mono ((r i x.1).on_path x.2).2).trans_lt
    ((u i j h x.1 y.1).trans_le (o.mono ((r j y.1).on_path y.2).1))

theorem restricted {r : Rows S f U l good F n} (u : Ordered w r)
    (sub : Less G F) {t : Fin m → Fin n} (v : StrictMono t) :
    Ordered w (take r sub (fun j _ => t j)) :=
  fun i j h x y => u (t i) (t j) (v h) (cast sub x) (cast sub y)

end
end Voronoi.Early
