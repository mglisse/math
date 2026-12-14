import Voronoi.Reach.Jump

/-!
# A rank split of constant multiplicity for comparable reaches
-/

namespace Voronoi.Reach

open Finset Exponent Exponent.Count Log.Cut.Overlap Short
open scoped Classical
noncomputable section

variable {α β ι : Type} {s t r d n m k b h q j a l : ℕ}
variable {F G T : α → α → Prop} {left : α → Prop}
variable {L R : α → α} {x y u v w z c : α}

variable {x y u v : ℕ}

abbrev Tile := ℕ × ℕ

/-- At scale q the second component gives a bin number among the
multiples of 2^q. Only three scales and three bins can be needed. -/
def tiles (x s : ℕ) : Finset Tile :=
  (univ : Finset (Fin 3 × Fin 3)).image fun ij =>
    let q := Nat.log 2 s - ij.1.val
    (q,x / 2^q - ij.2.val)

theorem few (x s : ℕ) : (tiles x s).card ≤ 9 :=
  card_image_le.trans (by simp)

theorem has_tile (x s d v : ℕ) (p : 0 < d) (bd : d ≤ s) (cap : s < 4*d)
    (low : v ≤ x/2^(Nat.log 2 d)) (high : x/2^(Nat.log 2 d) ≤ v+2) :
    (Nat.log 2 d,v) ∈ tiles x s := by
  let q := Nat.log 2 d
  let l := Nat.log 2 s
  have a : q ≤ l := Nat.log_mono_right bd
  have g : l < q + 3 := by
    refine Nat.log_lt_of_lt_pow (p.trans_le bd).ne' (cap.trans ?_)
    have b : d < 2^(q+1) := Nat.lt_pow_succ_log_self (by decide) _
    rw [pow_add] at b ⊢
    omega
  let i : Fin 3 := ⟨l-q,by omega⟩
  let j : Fin 3 := ⟨x/2^q-v,by unfold q; omega⟩
  refine mem_image.mpr ⟨(i,j),mem_univ _,?_⟩
  change (l-i.val,x/2^(l-i.val)-j.val) = (q,v)
  have e : l-i.val = q := by unfold i; simp only; omega
  rw [e]
  exact Prod.ext rfl (by change x/2^q-(x/2^q-v) = v; unfold q; omega)

theorem ratio_div (x y d k : ℕ) (pk : 0 < k)
    (eq : y = x+d) (lo : k ≤ d) (hi : d < k*2) :
    x/k < y/k ∧ y/k ≤ x/k+2 := by
  have m := Nat.mul_div_le x k
  have n := Nat.lt_mul_div_succ x pk
  rw [Nat.mul_add,Nat.mul_one] at n
  constructor
  · apply (Nat.le_div_iff_mul_le pk).mpr
    rw [Nat.succ_eq_add_one,Nat.add_mul,one_mul,mul_comm (x/k)]
    omega
  · apply Nat.lt_succ_iff.mp
    apply (Nat.div_lt_iff_lt_mul pk).mpr
    rw [Nat.succ_eq_add_one,Nat.add_mul,Nat.add_mul,one_mul,mul_comm (x/k)]
    omega

def Sides (m : Tile) (x y : ℕ) :=
  x/2^m.1 ≤ m.2 ∧ m.2 < y/2^m.1

theorem separate (x y s t : ℕ) (lt : x < y)
    (ls : y-x < s) (hs : s < 4*(y-x)) (lt' : y-x < t) (ht : t < 4*(y-x)) :
    ∃ m ∈ tiles x s, m ∈ tiles y t ∧ Sides m x y := by
  let d := y-x
  let k := 2^(Nat.log 2 d)
  have pd : 0 < d := Nat.sub_pos_of_lt lt
  have low : k ≤ d := Nat.pow_log_le_self _ pd.ne'
  have high : d < k*2 := by
    simpa only [k,pow_succ] using Nat.lt_pow_succ_log_self (by decide : 1 < 2) d
  obtain ⟨a,b⟩ := ratio_div x y d k (by unfold k; positivity) (by unfold d; omega) low high
  exact ⟨_,has_tile x s d (x/k) pd ls.le hs le_rfl (Nat.le_add_right _ _),
    has_tile y t d _ pd lt'.le ht a.le b,le_rfl,a⟩

theorem Sides.lt {m : Tile} (a : Sides m x y) (c : Sides m u v) : x < v :=
  lt_of_not_ge fun d => (a.1.trans_lt c.2).not_ge (Nat.div_le_div_right d)

end
end Voronoi.Reach
