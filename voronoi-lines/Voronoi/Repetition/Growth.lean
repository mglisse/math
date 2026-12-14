import Voronoi.Repetition.Count
import Voronoi.Short.Slow

/-!
# Polynomial dependence on the binary length of the tree height
-/

namespace Voronoi.Repetition

open Finset Timeline
open scoped Classical
noncomputable section

variable {α β ι : Type} [Fintype α] [LinearOrder ι]
variable {A : α × α → Finset ι} {E F : Finset (α × α)} {P : α → Finset ι}
variable {T S U : Finset ι} {v w z : List Bool} {a c : Bool}
variable {b d h i j k l m n p q r s t D B X Y : ℕ}

open Rate

variable {f g : ℕ → ℕ}

def Small (f : ℕ → ℕ) :=
  ∃ p : ℕ → ℕ, Poly p ∧ ∀ h : ℕ, f h ≤ p (Nat.log 2 h)

namespace Small

theorem bound (p : Small f) : ∃ k : ℕ, ∀ h, f h ≤ (Nat.log 2 h + 2)^k := by
  obtain ⟨_,⟨k,c⟩,l⟩ := p
  exact ⟨k,fun h => (l h).trans (c _)⟩

theorem const (a : ℕ) : Small (fun _ => a) := ⟨_,Poly.const a,fun _ => le_rfl⟩

theorem log : Small (Nat.log 2) := ⟨_,Poly.var,fun _ => le_rfl⟩

theorem mono (p : Small f) (s : ∀ h, g h ≤ f h) : Small g := by
  obtain ⟨u,v,w⟩ := p
  exact ⟨u,v,fun h => (s h).trans (w h)⟩

theorem add (p : Small f) (q : Small g) : Small (fun h => f h + g h) := by
  obtain ⟨_,v,w⟩ := p
  obtain ⟨_,x,y⟩ := q
  exact ⟨_,v.add x,fun h => Nat.add_le_add (w h) (y h)⟩

theorem mul (p : Small f) (q : Small g) : Small (fun h => f h * g h) := by
  obtain ⟨_,v,w⟩ := p
  obtain ⟨_,x,y⟩ := q
  exact ⟨_,v.mul x,fun h => Nat.mul_le_mul (w h) (y h)⟩

theorem pow (p : Small f) (k : ℕ) : Small (fun h => (f h)^k) := by
  obtain ⟨_,v,w⟩ := p
  exact ⟨_,v.pow k,fun h => Nat.pow_le_pow_left (w h) k⟩

theorem repeat_factor (b : ℕ) : Small (factor b) := by
  have t : Small bits := log.add (const 1)
  have s : Small (cap b) := (t.add (const 1)).pow b
  have l : Small (listCost b) := (((t.mul (const b)).add (const 2)).mul (t.add (const 1))).pow b
  have u : Small (maximum b) := (s.add (const 1)).mul ((s.add (const 2)).pow (5*b))
  have p : Small (pathCost b) := (const 1).add (t.mul s)
  have g : Small (branchCost b) :=
    ((((const 2).mul u).add (const 1)).mul (const (2^b))).mul ((const 2).mul l)
  exact (((const 2).add ((const 2).mul p)).mul (((const 1).add u).add g)).add
    ((const 2).mul (t.mul ((const (2^b)).mul (t.pow b))))

theorem price (b : ℕ) : Small (Short.price b) := by
  cases b with
  | zero => exact (const 2).mono fun _ => Nat.find_min' _ (Timeline.base _)
  | succ b => exact (repeat_factor _).mono fun _ => Nat.find_min' _ (estimate (Nat.succ_pos b) _)

theorem costs (p : Short.Slow f) : Small f := by
  induction p with
  | const a => exact const a
  | log => exact log
  | repeatPrice b => exact price b
  | mono _ s x => exact x.mono s
  | add _ _ p q => exact p.add q
  | mul _ _ p q => exact p.mul q

end Small

theorem price_bound (b : ℕ) :
    ∃ k : ℕ, ∀ h : ℕ,
      Estimate b (2^h) ((Nat.log 2 h+2)^k) ((Nat.log 2 h+2)^k) := by
  obtain ⟨k,p⟩ := (Small.price b).bound
  exact ⟨k,fun h => (Short.valid b h).larger le_rfl (p h) (p h)⟩

end
end Voronoi.Repetition
