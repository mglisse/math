import Voronoi.Falling.Rules

/-!
# Two reserved observations give one column throughout the graph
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

abbrev many (m : ℕ) := Fintype.card (Bool × Bool) * (m+2)
def fee (m : ℕ) (f : ℕ → ℕ) := fun j => Fintype.card (Bool × Bool)^(many m+1)*f j

theorem fee_slow (m : ℕ) (s : Slow f) : Slow (fee m f) := (Slow.const _).mul s

def Run (c ε η J : ℝ) (n m : ℕ) (f : ℕ → ℕ) :=
  ∀ q (S : Sample R3 χ) h w p (tag : Keys S n) axis s F, Plan S c ε η J h w p tag axis →
    ∀ U : Fin (m+1) → Finset (Finset S.label), (∀ r, U r ⊆ S.M) →
    (∀ ⦃r r'⦄, r < r' → ∀ i ∈ U r, ∀ j ∈ U r', Before S w i j ∧ w i ≤ 2*w j) →
    (∀ x y, F x y → ∀ r, ∃ i ∈ U r, ∃ z, Pinned S w ε s i x y z) →
    Sparse univ F q (f (levels S.n))

theorem run (d : Scales.Run (χ:=χ) c ε η J n m f) : Run (χ:=χ) c ε η J n (many m) (fee m f) := by
  intro q S h w p tag axis s F b U sub gap cover
  let step := fun (k : Bool × Bool) r x y =>
    ∃ i ∈ U r, Pinned S w ε s i x y (if k.1 then y else x) ∧
      decide (Agree tag axis i x y) = k.2
  refine Sparse.steps step (Nat.lt_succ_self (Fintype.card (Bool × Bool)*(m+2))) ?_ ?_
  · intro x y g v
    obtain ⟨i,u,z,e⟩ := cover _ _ g v
    rcases e.first with rfl|rfl
    · exact ⟨(false,_),i,u,e,rfl⟩
    exact ⟨(true,_),i,u,e,rfl⟩
  intro k r
  let first := fun v : Fin (m+1) => r v.castSucc.castSucc
  let mid := r (Fin.last (m+1)).castSucc
  let last := r (Fin.last (m+2))
  have before (v) : first v < mid := r.strictMono (by simp)
  have after : mid < last := r.strictMono (by simp)
  have inc : StrictMono first := fun _ _ e => r.strictMono (by simpa using e)
  let A := fun i => ∃ v, i ∈ U (first v)
  let good := fun i x y z => Pinned S w ε s i x y z ∧ A i ∧
    (k.2 = true → Agree tag axis i x y) ∧ (k.2 = false → ∀ j, A j → h i ≤ h j)
  have rules : Scales.Rules S c ε η J p w tag axis s good (Before S w) := by
    refine b.rules (fun _ _ _ _ a => a.1) ?_
    intro i j x y z x' y' z' g l
    cases e : k.2
    · exact .inl (le_antisymm (g.2.2.2 e _ l.2.1) (l.2.2.2 e _ g.2.1))
    exact .inr (g.2.2.1 e)
  refine d q S p w tag axis s good _ _ rules (U ∘ first) (fun _ _ e _ v _ v' =>
    (gap (inc e) _ v _ v').1) ?_
  intro x y hit v
  obtain ⟨i,mi,t,eq⟩ := hit.2 v.castSucc.castSucc
  refine ⟨i,mi,_,t,⟨v,mi⟩,fun e => of_decide_eq_true (eq.trans e),?_⟩
  intro bad j a
  obtain ⟨v',mj⟩ := a
  obtain ⟨l,ml,u,ne⟩ := hit.2 (Fin.last (m+1)).castSucc
  obtain ⟨w₀,mw,z,_⟩ := hit.2 (Fin.last (m+2))
  have o := b.exception t z (gap ((before v).trans after) _ mi _ mw).1
    (of_decide_eq_false (eq.trans bad))
  have e := b.exception u z (gap after _ ml _ mw).1 (of_decide_eq_false (ne.trans bad))
  have small := (gap (before v') _ mj _ ml).2
  have g : 2*S.d j ≤ S.d w₀ := by
    linarith only [e.1,small,b.toBorrow.small (sub _ mj),S.positive_d _ (sub _ mj)]
  exact o.2.trans_le (b.order _ (sub _ mj) _ z.hit.mem g)

end
end Voronoi.Falling
