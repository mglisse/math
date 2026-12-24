import Voronoi.Tables.Local

/-!
# Counting the part whose radius is far below the recorded maximum
-/

namespace Voronoi.Tables

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

open Rails Precision SpatialTree Portions
variable {χ : Option ℕ}
variable {S : Sample R3 χ} {a t : Finset S.label → ℝ}
variable {A B : Finset ↥S.M} {i j k l : ↥S.M} {n m K D : ℕ}
variable {b : ↥S.M → ℕ} {x y z : ↥S.M → S.label} {R : ↥S.M → ℝ}
variable {X : Finset R3} {f : SpatialTree.Levels X} {s u v : ↥S.M → Node f}
variable {U : Finset ((S.label × S.label) × Node f)}

structure Ledger (S : Sample R3 χ) (a t : Finset S.label → ℝ)
    (A : Finset ↥S.M) (n : ℕ) (b : ↥S.M → ℕ)
    (x y z : ↥S.M → S.label) (s u v : ↥S.M → Node f)
    (U : Finset ((S.label × S.label) × Node f)) : Prop where
  bands : Bands S a A n b
  first : Side S a t A n b x y z
  second : Side S a t A n b y x z
  short : Listed A U x y s
  left : Listed A U x z u
  right : Listed A U y z v
  location : Placed S t A s
  here : Placed S t A u
  there : Placed S t A v

namespace Ledger
variable (p : Ledger S a t A n b x y z s u v U)
variable {g : ℕ → ℕ} {Y : R3}
include p

theorem sub (d : B ⊆ A) : Ledger S a t B n b x y z s u v U :=
  ⟨p.bands.sub d,p.first.sub d,p.second.sub d,p.short.sub d,p.left.sub d,p.right.sub d,
    fun _ e => p.location _ (d e),fun _ e => p.here _ (d e),fun _ e => p.there _ (d e)⟩

theorem far_bound (single : One A b x y z K) (pack : Spatial.Packing R3 3 D)
    (t₀ : Rungs.Test (χ:=χ) m g) (cap : Travel.Cap S Y)
    (w : Coherent A x y s R) (r : Reading S a t A n b x y s R)
    (far : ∀ i ∈ A, Far S b R i) :
    A.card ≤ U.card * Scopes.toll (n*12) D 3 m (levels S.n) K
      (Orders.density (g (levels S.n))) := by
  have sm : Fintype.card ↥S.M ≤ 2^(levels S.n) := by
    rw [Fintype.card_coe]
    exact S.size.trans (levels_large _).le
  refine Scopes.count pack sm (Tables.location w r) p.short.records p.left.records p.right.records
    (few p.bands p.first p.here) (few p.bands p.second p.there)
    (localized p.first r p.here) (localized p.second r.rev p.there)
    ?_ (single.inside n s R)
  convert test t₀ cap p.bands p.first p.second r far using 1
  unfold point words Scopes.send
  congr!

theorem by_index (single : One A b x y z K) (small : Few A b (record x y s) m) :
    A.card ≤ U.card * ((m+6)*K) := by
  let T := A.image b
  have e : A.card = ∑ t ∈ T, (part A b t).card := by
    have d := card_eq_sum_card_fiberwise (f:=b) (t:=T) fun i hi => mem_image_of_mem _ hi
    convert d using 1
    apply sum_congr rfl
    intro t _
    unfold part
    congr!
  have f₀ := single.local_bound (v:=b) fun _ _ g => g
  have w := sum_le_sum (s:=T) fun i _ => f₀ i
  simp only [← mul_sum,load,sum_add_distrib] at w
  rw [e]
  refine w.trans ?_
  have t := Nat.mul_le_mul_left K (Nat.add_le_add (tally p.short small T)
    (Nat.add_le_add (tally p.left (few p.bands p.first p.here) T)
      (tally p.right (few p.bands p.second p.there) T)))
  have g : K*(m*U.card+(3*U.card+3*U.card)) = U.card*((m+6)*K) := by ring
  convert t.trans_eq g using 1
  congr!

end Ledger

end
end Voronoi.Tables
