import Voronoi.Alternation.Gate
import Voronoi.Log.PlaneSteps

/-!
# An iterated logarithm when a fixed plane separates the two contacts
-/

namespace Voronoi.Alternation

open Finset Log Log.Sweep Exponent Exponent.Count
open scoped Classical
variable {how : WalkTest.Method}
variable {α β γ ι κ : Type} {s t r d n m k b h q : ℕ}

open Set Filter Split Exponent.Nearest LiftedSlice
open scoped Topology
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {A : α → Site E} {V : Finset α} {s : α → Bool} {F : α → α → Prop}
variable {U W : E} {l : ℕ}
variable {M : Wall E} {G : Gate E} {X Y : E} {i j x y : α} {a z u v : ℝ}
variable [Fintype α] [DecidableEq α] {left : α → Prop}
variable {L H : Fin b → ℝ}

def planes (how : WalkTest.Method) (b r h : ℕ) := cost how b r h + cost how b r h

theorem finish (codes : Gate.Codes E m) (sk : Skew A)
    (size : (Fintype.card α)^4 ≤ 2^h) (big : layers how (loss m) r ≤ b)
    (lr : ∀ ⦃x y⦄, F x y → left x ∧ ¬left y)
    (ord : ∀ ⦃i j⦄, i < j → H i < L j)
    (pass : ∀ ⦃x y⦄, F x y → ∀ t, ∃ X, Step G A V s x y X (L t) (H t)) :
    Sparse univ F q (planes how b r h) := by
  let v (e : Edges F) := e.val.1
  let w (e : Edges F) := e.val.2
  have simple : Function.Injective (fun e => (v e,w e)) :=
    fun _ _ g => Subtype.ext g
  choose X g using fun t (e : Edges F) => pass e.property t
  have card : (Fintype.card (Edges F))^2 ≤ 2^h := by
    refine le_trans (Nat.pow_le_pow_left (Fintype.card_subtype_le _) 2) ?_
    rw [Fintype.card_prod,← sq,← pow_mul]
    exact size
  have a := step_bound (how:=how) (r:=r) codes sk simple ord g card (by rwa [Fintype.card_fin])
  rw [Fintype.card_fin] at a
  exact a.sparse lr (fun i j e => ⟨⟨(i,j),e⟩,mem_univ _,rfl,rfl⟩)

def poles (how : WalkTest.Method) (m r : ℕ) := Fintype.card Bool * layers how (loss m) r + 1

def sideCost (how : WalkTest.Method) (m r h : ℕ) :=
  (Fintype.card Bool)^(poles how m r) * planes how (layers how (loss m) r+1) r h

theorem one (seed : Frame E) (codes : Gate.Codes E m) (sk : Skew A)
    (size : (Fintype.card α)^4 ≤ 2^h) (lr : ∀ ⦃x y⦄, F x y → left x ∧ ¬left y)
    {L H : Fin (poles how m r+1) → ℝ}
    (ord : ∀ ⦃i j⦄, i < j → H i < L j)
    (pass : ∀ ⦃x y⦄, F x y → ∀ t, through M A V s x y (L t) (H t)) :
    Sparse univ F q (sideCost how m r h) := by
  by_cases used : ∃ x y, F x y
  case neg => exact Sparse.empty fun _ _ g => used ⟨_,_,g⟩
  obtain ⟨i,j,f⟩ := used
  obtain ⟨_,early,first⟩ := pass f 0
  obtain ⟨R,test⟩ := Wall.reserve seed sk early first
  let C := fun (j : Bool) (t : Fin (poles how m r)) x y =>
    ∃ X, Step (R j) A V s x y X (L t.succ) (H t.succ)
  refine Sparse.steps (m:=layers how (loss m) r) C (Nat.lt_succ_self _) ?_ ?_
  · intro x y g t
    obtain ⟨X,p,split⟩ := pass g t.succ
    obtain ⟨r,h⟩ := test p (ord (Fin.succ_pos t)) split
    exact ⟨r,X,h⟩
  · intro a d
    exact finish (how:=how) (r:=r) (G:=R a) (s:=s) (V:=V) (L:=fun i => L (d i).succ) (H:=fun i => H (d i).succ)
      codes sk size (Nat.le_succ _) (fun _ _ g => lr g.1)
      (fun _ _ lt => ord (Fin.succ_lt_succ_iff.mpr (d.strictMono lt))) (fun _ _ g => g.2)

theorem side_bound (how : WalkTest.Method) (m r : ℕ) : Agreement.Bound r (sideCost how m (r+1)) := by
  have p := cost_bound how (layers how (loss m) (r+1)+1) r
  exact (Agreement.Bound.const _).mul (p.add p)

end Voronoi.Alternation
