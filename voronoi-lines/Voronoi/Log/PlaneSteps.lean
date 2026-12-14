import Voronoi.Log.Reserved

/-!
# Counting witnesses separated by one oriented plane
-/

namespace Voronoi.Log

open Finset Exponent Exponent.Count
open scoped Classical

variable {α β γ ι κ : Type} {s t r d n m k b h q : ℕ}
namespace Sweep

open Set Filter Split Exponent.Nearest LiftedSlice
open scoped Topology
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {A : α → Site E} {V : Finset α} {s : α → Bool} {F : α → α → Prop}
variable {U W : E} {l : ℕ}
variable {M : Wall E} {G : Gate E} {X Y : E} {i j x y : α} {a z u v : ℝ}
variable [Fintype α] [DecidableEq α] {left : α → Prop}
variable {L H : Fin b → ℝ}

abbrev Edges (F : α → α → Prop) := {e : α × α // F e.1 e.2}

def count (b h : ℕ) := Cut.Overlap.cost b h + Cut.Overlap.cost b h

theorem finish (codes : Gate.Codes E m) (sk : Skew A)
    (size : (Fintype.card α)^4 ≤ 2^h) (big : Cut.Overlap.layers (loss m) ≤ b)
    (lr : ∀ ⦃x y⦄, F x y → left x ∧ ¬left y)
    (ord : ∀ ⦃i j⦄, i < j → H i < L j)
    (pass : ∀ ⦃x y⦄, F x y → ∀ t, ∃ X, Step G A V s x y X (L t) (H t)) :
    Sparse univ F q (count b h) := by
  let v (e : Edges F) := e.val.1
  let w (e : Edges F) := e.val.2
  have simple : Function.Injective (fun e => (v e,w e)) :=
    fun _ _ g => Subtype.ext g
  choose X g using fun t (e : Edges F) => pass e.property t
  have card : (Fintype.card (Edges F))^2 ≤ 2^h := by
    refine le_trans (Nat.pow_le_pow_left (Fintype.card_subtype_le _) 2) ?_
    rw [Fintype.card_prod,← sq,← pow_mul]
    exact size
  have a := step_bound codes sk simple ord g card (by rwa [Fintype.card_fin])
  rw [Fintype.card_fin] at a
  exact a.sparse lr (fun i j e => ⟨⟨(i,j),e⟩,mem_univ _,rfl,rfl⟩)

def poles (m : ℕ) := Fintype.card Bool * Cut.Overlap.layers (loss m) + 1

def sideCost (m h : ℕ) :=
  (Fintype.card Bool)^(poles m) * count (Cut.Overlap.layers (loss m)+1) h

def through (M : Wall E) (A : α → Site E) (V : Finset α) (s : α → Bool)
    (x y : α) (a z : ℝ) :=
  ∃ X, Occurs A V s x y X a z ∧ M.Splits ((A x).foot X) ((A y).foot X)

theorem one (seed : Frame E) (codes : Gate.Codes E m) (sk : Skew A)
    (size : (Fintype.card α)^4 ≤ 2^h) (lr : ∀ ⦃x y⦄, F x y → left x ∧ ¬left y)
    {L H : Fin (poles m+1) → ℝ}
    (ord : ∀ ⦃i j⦄, i < j → H i < L j)
    (pass : ∀ ⦃x y⦄, F x y → ∀ t, through M A V s x y (L t) (H t)) :
    Sparse univ F q (sideCost m h) := by
  by_cases used : ∃ x y, F x y
  case neg => exact Sparse.empty fun _ _ g => used ⟨_,_,g⟩
  obtain ⟨i,j,f⟩ := used
  obtain ⟨_,early,first⟩ := pass f 0
  obtain ⟨R,test⟩ := Wall.reserve seed sk early first
  let C := fun (r : Bool) (t : Fin (poles m)) x y =>
    ∃ X, Step (R r) A V s x y X (L t.succ) (H t.succ)
  refine Sparse.steps (m:=Cut.Overlap.layers (loss m)) C (Nat.lt_succ_self _) ?_ ?_
  · intro x y g t
    obtain ⟨X,p,split⟩ := pass g t.succ
    obtain ⟨r,h⟩ := test p (ord (Fin.succ_pos t)) split
    exact ⟨r,X,h⟩
  · intro r d
    exact finish (G:=R r) (s:=s) (V:=V) (L:=fun i => L (d i).succ) (H:=fun i => H (d i).succ)
      codes sk size (Nat.le_succ _) (fun _ _ g => lr g.1)
      (fun _ _ lt => ord (Fin.succ_lt_succ_iff.mpr (d.strictMono lt))) (fun _ _ g => g.2)

def tries (m : ℕ) := Fintype.card (Fin 3) * poles m + 1
def axisCost (m h : ℕ) := (Fintype.card (Fin 3))^(tries m) * sideCost m h

theorem three (seed : Frame E) (codes : Gate.Codes E m) (sk : Skew A)
    (size : (Fintype.card α)^4 ≤ 2^h) (lr : ∀ ⦃x y⦄, F x y → left x ∧ ¬left y)
    {L H : Fin (tries m) → ℝ} (M : Fin 3 → Wall E)
    (ord : ∀ ⦃i j⦄, i < j → H i < L j)
    (pass : ∀ ⦃x y⦄, F x y → ∀ t, ∃ k, through (M k) A V s x y (L t) (H t)) :
    Sparse univ F q (axisCost m h) := by
  let C := fun k t x y => through (M k) A V s x y (L t) (H t)
  refine Sparse.steps (m:=poles m) C (Nat.lt_succ_self _) (fun _ _ g => pass g) ?_
  intro r d
  exact one (M:=M r) (V:=V) (s:=s) (L:=L ∘ d) (H:=H ∘ d) seed codes sk size
    (fun _ _ g => lr g.1) (fun _ _ lt => ord (d.strictMono lt)) (fun _ _ g => g.2)

def span (m : ℕ) := 5*(tries m+1)
def rankCost (m h : ℕ) := (2*h)^5*((2*h)^5*axisCost m h)

def checkpoint (m : ℕ) (i : Fin 5) : Fin (span m) :=
  ⟨i.val*(tries m+1),Nat.mul_lt_mul_of_pos_right i.isLt (Nat.succ_pos _)⟩

omit [Fintype α] [DecidableEq α] in
theorem between {i j : Fin 5} (m : ℕ) (lt : i < j) :
    ∃ t : Fin (tries m) → Fin (span m), StrictMono t ∧
      ∀ k, checkpoint m i < t k ∧ t k < checkpoint m j := by
  have large (k : Fin (tries m)) :
      i.val*(tries m+1)+k.val+1 < (checkpoint m j).val := by
    have e := Nat.mul_le_mul_right (tries m+1) (show i.val+1 ≤ j.val from lt)
    rw [add_mul,one_mul] at e
    change _ < j.val*(tries m+1)
    omega
  refine ⟨fun k => ⟨_,(large k).trans (checkpoint m j).isLt⟩,?_,?_⟩
  · intro a b l
    exact Nat.succ_lt_succ (Nat.add_lt_add_left l _)
  · intro k
    exact ⟨Nat.lt_succ_of_le (Nat.le_add_right _ _),large k⟩

theorem common (seed : Frame E) (codes : Gate.Codes E m) (sk : Skew A)
    (size : (Fintype.card α)^4 ≤ 2^h) (lr : ∀ ⦃x y⦄, F x y → left x ∧ ¬left y)
    {L H : Fin (span m) → ℝ}
    (ord : ∀ ⦃i j⦄, i < j → H i < L j)
    (pass : ∀ ⦃x y⦄, F x y → ∀ t, ∃ X, Occurs A V s x y X (L t) (H t)) :
    Sparse univ F q (rankCost m h) := by
  have cap : (univ : Finset α).card ≤ 2^h := by
    rw [card_univ]
    exact (Nat.le_self_pow (by decide : 4 ≠ 0) _).trans size
  refine Wall.checkpoints seed sk s (H ∘ checkpoint m) cap (fun x y g =>
    ⟨mem_univ _,mem_univ _,fun e => (lr g).2 (e ▸ (lr g).1)⟩) ?_
  intro T i j ij M sub cov
  obtain ⟨d,inc,gap⟩ := between m ij
  refine three (L:=L ∘ d) (H:=H ∘ d) (V:=V) (s:=s) seed codes sk size
    (fun _ _ g => lr (sub g)) M (fun _ _ lt => ord (inc lt)) ?_
  intro x y g t
  obtain ⟨X,p⟩ := pass (sub g) (d t)
  obtain ⟨Y,b⟩ := pass (sub g) (checkpoint m j)
  have l := ord (gap t).1
  have r := (ord (gap t).2).le.trans (b.left.1.trans b.left.2)
  obtain ⟨k,e⟩ := cov g X p.win.first p.win.second
    ⟨l.le.trans p.left.1,p.left.2.trans r⟩ ⟨l.le.trans p.right.1,p.right.2.trans r⟩
  exact ⟨k,X,p,e⟩

end Sweep

end Voronoi.Log
