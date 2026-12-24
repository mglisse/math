import Voronoi.Depths.Drop

/-!
# Charging both depths over all snapped dyadic scales
-/

namespace Voronoi.Depths

open Finset Branches
open scoped Classical
noncomputable section

variable {γ : Type} [PartialOrder γ]
variable {A R V U : Finset γ} {j : γ → ℤ} {F n k : ℕ} {a b c d v w : γ}
variable {G H L : ℤ} {f g : γ → γ}

def shade (j : γ → ℤ) (G : ℤ) (v : γ) := (j v / G % 6).toNat

omit [PartialOrder γ] in
theorem same_shade (h : 0 < G) (a : G ∣ j v) (b : G ∣ j w)
    (l : shade j G v = shade j G w) :
    j v = j w ∨ j v + 6*G ≤ j w ∨ j w + 6*G ≤ j v := by
  unfold shade at l
  have x := Int.ediv_mul_cancel a
  have y := Int.ediv_mul_cancel b
  have t : j v / G = j w / G ∨ j v / G + 6 ≤ j w / G ∨ j w / G + 6 ≤ j v / G :=
    by omega
  rcases t with p|p|p
  · rw [← x,← y,p]
    exact .inl rfl
  · exact .inr (.inl (by simpa only [add_mul,x,y] using mul_le_mul_of_nonneg_right p h.le))
  · exact .inr (.inr (by simpa only [add_mul,x,y] using mul_le_mul_of_nonneg_right p h.le))

theorem at_scale (τ : Tree γ F) (z : StrictAnti j) (h : 0 < G)
    (test : ∀ v ∈ V, Double A j G v) (snap : ∀ v ∈ V, G ∣ j v) :
    V.card + 12 * packing A j (256*G) ≤ 12 * packing A j G := by
  have s : ∀ v ∈ V, shade j G v ∈ range 6 := fun _ _ => mem_range.mpr (by unfold shade; omega)
  have p := sum_le_sum (s:=range 6) (fun u _ =>
    spaced (A:=A) (V:=V.filter fun v => shade j G v = u) τ z h
      (fun v i => test v (mem_filter.mp i).1)
      (fun v i w k => same_shade h (snap v (mem_filter.mp i).1)
        (snap w (mem_filter.mp k).1) ((mem_filter.mp i).2.trans (mem_filter.mp k).2.symm)))
  rw [sum_add_distrib,← card_eq_sum_card_fiberwise (s:=V) (t:=range 6) (f:=shade j G) (fun v i => s v i),sum_const,sum_const,card_range,
    smul_eq_mul,smul_eq_mul] at p
  omega

theorem shifted (c : ℕ → ℕ) (n k : ℕ) :
    (∑ i ∈ range n, c i) + ∑ i ∈ range k, c (n+i) =
      (∑ i ∈ range k, c i) + ∑ i ∈ range n, c (k+i) := by
  rw [← sum_range_add,← sum_range_add,add_comm n]

theorem two_depths (τ : Tree γ F) (z : StrictAnti j) (A : Finset γ) (V : ℕ → Finset γ)
    (n : ℕ) (test : ∀ i < n, ∀ v ∈ V i, Double A j (2^i) v)
    (snap : ∀ i < n, ∀ v ∈ V i, (2:ℤ)^i ∣ j v) :
    ∑ i ∈ range n, (V i).card ≤ 96 * A.card := by
  let c := fun i : ℕ => packing A j (2^i)
  have p : ∀ i ∈ range n, (V i).card + 12 * c (8+i) ≤ 12 * c i := by
    intro i m
    unfold c
    rw [pow_add]
    exact at_scale τ z (by positivity : 0 < (2:ℤ)^i) (test i (mem_range.mp m))
      (snap i (mem_range.mp m))
  have top : (∑ i ∈ range 8, c i) ≤ 8*A.card :=
    (sum_le_sum (fun i _ => packing_le A j ((2:ℤ)^i))).trans (by simp)
  have s := sum_le_sum p
  rw [sum_add_distrib,← mul_sum,← mul_sum] at s
  have := shifted c n 8
  omega

end
end Voronoi.Depths
