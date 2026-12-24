import Voronoi.Envelope.Priority

/-!
# Counting the parameters giving isolated meetings
-/

namespace Voronoi.Envelope

open Finset Filter Exponent
open scoped Classical Topology
noncomputable section

variable {α : Type} {S : Finset α} {a b c k x : α}
variable {d e t u v w z l h : ℝ} {M T : Finset ℝ} {m n p q r s : ℕ}
variable {C : Sheet} {P Q : Obstacle} {L : α → Obstacle}

/-- The selected inequalities bind. Every other inequality holds
at the same position, including inequalities with nonconvex slices. -/
def Event (L : α → Obstacle) (S : Finset α) (d e t z : ℝ) :=
  (∀ c ∈ S, (L c).test t z ≤ 0) ∧ ∃ a ∈ S, ∃ b ∈ S, Touch (L a) (L b) d e t z

theorem Event.unique (p : Event L S d e t z) (q : Event L S d e t w) : z = w := by
  obtain ⟨u,a,ma,b,mb,x⟩ := p
  obtain ⟨v,i,mi,j,mj,y⟩ := q
  exact x.nonflat.elim (EndAt.unique x.1.1 y.1.1 (v a ma) (u i mi))
    (EndAt.unique x.1.2 y.1.2 (v b mb) (u j mj))

variable [LinearOrder α]

theorem Event.canonical (p : Event L S d e t z) :
    ∃ a b, Selected L S d t a ∧ Selected L S e t b ∧ Touch (L a) (L b) d e t z := by
  obtain ⟨w,a,ma,b,mb,h⟩ := p
  obtain ⟨i,u,r⟩ := first_exists ma L d t
  obtain ⟨j,v,s⟩ := first_exists mb L e t
  have g := h.replace r s
  exact ⟨i,j,chosen u g.1.1 w,chosen v g.1.2 w,g⟩

theorem parameters {f : ℕ → ℕ} (a : AgreeOff s) (b : LiftOff p)
    (w : Columns.Allowance (2*s) p f) (small : S.card ≤ n)
    (obs : ∀ t ∈ T, ∃ z, Event L S d e t z) : T.card ≤ S.card*f n := by
  rcases T.eq_empty_or_nonempty with l|⟨t,mt⟩
  · simp [l]
  obtain ⟨_,_,i,_⟩ := obs t mt
  letI : Nonempty α := ⟨i⟩
  have hit (t) (l : t ∈ T) : ∃ i j z,
      Selected L S d t i ∧ Selected L S e t j ∧ Touch (L i) (L j) d e t z := by
    obtain ⟨z,h⟩ := obs t l
    obtain ⟨i,j,u,v,m⟩ := h.canonical
    exact ⟨i,j,z,u,v,m⟩
  choose! i j z h using hit
  apply w.count small (a.column (fun t m => (h t m).1)) (a.column (fun t m => (h t m).2.1))
  intro x _ y _
  obtain ⟨D,s,g⟩ := b (L x) (L y) d e
  refine ⟨D,s,?_⟩
  intro t m u v
  have p := (h t m).2.2
  rw [u,v] at p
  exact p.cut g

end
end Voronoi.Envelope
