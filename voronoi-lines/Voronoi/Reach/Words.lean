import Voronoi.Reach.Count
import Voronoi.Reach.Close
import Voronoi.Exponent.Codes

/-!
# Trading ratios for a choice of one of three cases
-/

namespace Voronoi.Reach

open Finset Exponent Exponent.Count Log.Cut.Overlap Short
open scoped Classical
noncomputable section

variable {α β ι : Type} {s t r d n m k b h q j a l : ℕ}
variable {F G T : α → α → Prop} {left : α → Prop}
variable {L R : α → α} {x y u v w z c : α}

variable {X : Fin b → Scene α h} {o : Scene α h}

def Way (o : Scene α h) (L R : α → α) (x y : α) : Option Bool → Prop
  | none => Close o L R x y
  | some false => ∃ d, Far o L R x y d
  | some true => ∃ d, Far o.rev R L y x d

theorem classify (o : Scene α h) (L R : α → α) (x y : α)
    (lt : o.r x < o.r y) (le : o.dist (L y) y ≤ o.dist x (R x)) :
    Close o L R x y ∨ ∃ d, Far o L R x y d := by
  obtain ⟨g,f⟩ := sizes_exist
    (lt_of_le_of_lt (Nat.sub_le _ (o.r x)) (o.cap (R x))) le (Nat.sub_pos_of_lt lt)
  cases g with
  | inl t =>
    have a : ∀ {s d : ℕ} {u : Bool}, close s d u → s < 4*d := by
      intro s d u z
      cases u <;> simp only [close, Bool.false_eq_true, if_false, if_true] at z <;> omega
    exact .inl ⟨a f.1,a f.2⟩
  | inr t => exact .inr ⟨(t.1,t.2,o.sign L x y),le,f,rfl⟩

theorem choices (o : Scene α h) (L R : α → α) (x y : α)
    (lt : o.r x < o.r y) : ∃ c, Way o L R x y c := by
  rcases le_total (o.dist (L y) y) (o.dist x (R x)) with l|l
  · rcases classify o L R x y lt l with a|a
    · exact ⟨none,a⟩
    · exact ⟨some false,a⟩
  · rcases classify o.rev R L y x (o.rev_lt.mpr lt)
        (by simpa only [Scene.reverse_dist] using l) with a|a
    · exact ⟨none,⟨by simpa only [Scene.reverse_dist] using a.high,
        by simpa only [Scene.reverse_dist] using a.low⟩⟩
    · exact ⟨some true,a⟩

def takeFirst (le : m ≤ n) : Fin m ↪o Fin n :=
  OrderEmbedding.ofStrictMono (fun i => Fin.castLE le i) (fun _ _ lt => lt)

def chunk (m k : ℕ) := m + 1 + 2*loss (k+k)
def need (m k : ℕ) := Fintype.card (Option Bool)*chunk m k+1

def cost (m k b l h : ℕ) :=
  Fintype.card (Option Bool)^b * (9*(9*l)+total (chunk m k+1) h)

variable [Fintype α] [DecidableEq α]

theorem selected (p : Checks X G k) (t : Through X G m l q)
    (many : need m k ≤ b)
    (lr : ∀ ⦃x y⦄, F x y → left x ∧ ¬left y)
    (incl : ∀ ⦃x y⦄, F x y → Refs X G L R x y) :
    Sparse univ F q (cost m k b l h) := by
  refine Sparse.steps (fun c i x y => Way (X i) L R x y c) many
    (fun x y e i => choices _ _ _ _ _ ((incl e).inc i)) ?_
  intro c d
  have refs ⦃x y⦄ (e : F x y) := (incl e).sub d
  cases c with
  | none =>
    have le : m+2 ≤ chunk m k+1 := by unfold chunk; omega
    refine Sparse.grow ?_ (Nat.le_add_right _ _)
    exact comparable (takeFirst le) (t.reindex d) (fun _ _ z => lr z.1)
      (fun _ _ z => refs z.1) (fun _ _ z => z.2)
  | some a =>
    refine Sparse.grow ?_ (Nat.le_add_left _ _)
    cases a
    · have big : 2*loss k < chunk m k+1 := by unfold chunk loss; omega
      exact longs (p.reindex d) big (fun _ _ z => lr z.1) (fun _ _ z => refs z.1)
        (fun _ _ z => z.2)
    · have big : 2*loss (k+k) < chunk m k+1 := by unfold chunk; omega
      let F' (y x) := F x y ∧ ∀ i, Way (X (d i)) L R x y (some true)
      exact (longs (F:=F') (p.rev.reindex d) big
        (left:=fun x => ¬left x) (fun _ _ z => ⟨(lr z.1).2,not_not.mpr (lr z.1).1⟩)
        (fun _ _ z => (refs z.1).rev) (fun _ _ z => z.2)).symm

end
end Voronoi.Reach
