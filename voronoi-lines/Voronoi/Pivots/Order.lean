import Voronoi.Pivots.Split

/-!
# Recovering an inequality from two pivot comparisons
-/

namespace Voronoi.Pivots

open Finset Fast Homogeneous Cohesion
open scoped Classical
noncomputable section

variable {α β γ ι : Type} {S T E F G : Finset α} {P Q : α → α → Prop}
variable {W J I : Finset ι} {C : ι → α → α → Prop} {D : ι → α → ℕ}
variable {m n h d b k i M r : ℕ} {a : Bool} {V : Bool → α → β} {U : Bool → α → γ}
variable {e f g x y z : α} {c : α → ℕ} {j : ι}

variable {t l u : ℕ} {R : α → ℕ} {v : α → β} {H : α → Finset ι}
open Repetition (row mid)

def resp (P : α → α → Prop) (c : α → ℕ) (x y : α) : Prop :=
  (P x y → c x ≤ c y) ∧ (P y x → c y ≤ c x)

theorem transfer (p : Strict S P) (o : Total P) (d : S.card ≤ 2^t)
    (h : x ∈ S) (l : y ∈ S) (u : P x y)
    (a : ∀ z ∈ list S (pos S P) t x, resp P c x z)
    (b : ∀ z ∈ list S (pos S P) t y, resp P c y z) : c x ≤ c y := by
  obtain ⟨z,m,n,e,f⟩ := shared l (pos_up p h l u) ((pos_lt p l).trans_le d)
  have w := sub _ _ _ _ m
  have g : c x ≤ c z :=
    (compare p o h w e).elim (fun eq => (congrArg c eq).le) (a _ m).1
  exact g.trans ((compare p o w l f).elim (fun eq => (congrArg c eq).le) (b _ n).2)

def faults (W : Finset ι) (D : ι → α → ℕ) (P : α → α → Prop) (x y : α) :=
  W.filter fun j => ¬resp P (D j) x y

def debit (S : Finset α) (W : Finset ι) (D : ι → α → ℕ) (P : α → α → Prop) (t : ℕ) (x : α) :=
  (list S (pos S P) t x).biUnion (faults W D P x)

theorem paid (m : j ∈ W) (h : j ∉ debit S W D P t x) :
    ∀ z ∈ list S (pos S P) t x, resp P (D j) x z := by
  intro z a
  exact Classical.byContradiction fun b => h
    (mem_biUnion.mpr ⟨z,a,mem_filter.mpr ⟨m,b⟩⟩)

end
end Voronoi.Pivots
