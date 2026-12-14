import Voronoi.AngularScale.Large

/-!
# Testing two neighbors, two references and one further edge
-/

namespace Voronoi.AngularScale

open Finset Exponent Exponent.Count Exponent.Nearest Angular AngularCount
open scoped Classical
noncomputable section

variable {E α : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {m n q B : ℕ} {a b c d i j h l y z : α} {F G : α → α → Prop}
variable {V : Finset α} {left : α → Prop} {L : α → Site E} {f : Frame E}
variable {ε K θ r x t : ℝ} {H X w : α → α → ℝ} {T : Fin m → ℝ}

/-- The extra edge hl can be one of cb and cd if only the first
four edges are needed. -/
theorem trial (s : Run G f L ε K T n) (t : Fin n ↪o Fin m)
    (cb : G c b) (cd : G c d) (hl : G h l) (ne : b ≠ d)
    (rb : Prior (fun k => statistic f L (T k)) G c b)
    (rd : Prior (fun k => statistic f L (T k)) G c d) :
    ∃ k F H X, Scene F f L ε K (T (t k)) H X ∧ (∀ ⦃i j⦄, F i j → G i j) ∧
      F c b ∧ F c d ∧ F h l ∧
      ((statistic f L (T (t k)) b < statistic f L (T (t k)) d ∧
        ∃ a, F a b ∧ statistic f L (T (t k)) a < statistic f L (T (t k)) c) ∨
       (statistic f L (T (t k)) d < statistic f L (T (t k)) b ∧
        ∃ a, F a d ∧ statistic f L (T (t k)) a < statistic f L (T (t k)) c)) := by
  obtain ⟨a,ab,u,v⟩ := rb
  obtain ⟨y,yd,w,z⟩ := rd
  let V : Finset α := {a,b,c,d,h,l,y}
  have small : V.card ≤ 7 := by
    unfold V
    apply (card_insert_le ..).trans
    apply Nat.succ_le_succ
    apply (card_insert_le ..).trans
    apply Nat.succ_le_succ
    apply (card_insert_le ..).trans
    apply Nat.succ_le_succ
    apply (card_insert_le ..).trans
    apply Nat.succ_le_succ
    apply (card_insert_le ..).trans
    apply Nat.succ_le_succ
    exact card_le_two
  obtain ⟨k,H,X,ok⟩ := s.check t V small
  let D := induced G V
  have p : D c b := ⟨cb,by simp [V]⟩
  have q : D c d := ⟨cd,by simp [V]⟩
  have e : D a b := ⟨ab,by simp [V]⟩
  have g : D y d := ⟨yd,by simp [V]⟩
  refine ⟨k,D,H,X,ok,fun _ _ g => g.1,p,q,⟨hl,by simp [V]⟩,?_⟩
  rcases lt_or_ge (statistic f L (T (t k)) b) (statistic f L (T (t k)) d) with l|l
  · exact .inl ⟨l,a,e,ok.strict (fst e) (fst p) u (v _)⟩
  · exact .inr ⟨ok.strict (snd q) (snd p) ne.symm l,y,g,ok.strict (fst g) (fst q) w (z _)⟩

def close (L : α → Site E) (i j : α) := ‖(L i).p‖ ≤ ‖(L j).p‖ ∧ ‖(L j).p‖ ≤ 2*‖(L i).p‖

theorem lone (s : Run G f L ε K T n) (g : Scale ε K)
    (le : n ≤ m) (small : ∀ ⦃i j⦄, G i j → close L i j) (cb : G c b) (cd : G c d)
    (rb : Prior (fun k => statistic f L (T k)) G c b)
    (rd : Prior (fun k => statistic f L (T k)) G c d) : b = d := by
  by_contra ne
  obtain ⟨k,F,H,X,ok,_,p,u,_,alt⟩ := trial s (Reach.takeFirst le) cb cd cb ne rb rd
  rcases alt with ⟨l,a,e,v⟩|⟨l,a,e,v⟩
  · exact (ok.far g e p u v l (small cb).1).not_ge (small cb).2
  · exact (ok.far g e u p v l (small cd).1).not_ge (small cd).2

theorem comparable [Fintype α] [DecidableEq α] (s : Run G f L ε K T n) (g : Scale ε K)
    (many : 2*n+1 ≤ m) (lr : ∀ ⦃x y⦄, G x y → left x ∧ ¬left y)
    (small : ∀ ⦃i j⦄, G i j → close L i j) : Sparse univ G q 3 := by
  refine AngularCount.select (l:=1) s.affine many lr ?_
  intro t F sub prior
  refine Reach.left_small (fun _ _ e => lr (sub e)) ?_
  intro i
  rw [card_le_one]
  intro a u b v
  have ma := (mem_filter.mp u).2
  have mb := (mem_filter.mp v).2
  exact lone (s.restrict t (fun _ _ g => g)) g le_rfl small
    (sub ma) (sub mb) (prior ma) (prior mb)

end
end Voronoi.AngularScale
