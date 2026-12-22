import Voronoi.Endpoint.Straddle

/-!
# Charging the splits to the number of chain pairs and branchings
-/

namespace Voronoi.Endpoint

open Finset Timeline Rounding Log Exponent.Spatial Orders.Space
open scoped Classical
noncomputable section

variable {α ι : Type} [LinearOrder ι]
variable {A B : α × α → Finset ι} {φ : α → ι → ι} {P : α → Finset ι}
variable {E : Type} [MetricSpace E] {S : Finset E} {p : α → ι → E}
variable {k n C D t s r L : ℕ} {K : ℝ} {x y : α} {i j l : ι}
variable {g : Grid p} {a : Bool} {e : α × α}
variable {d h b m R : ℕ} {u v w y' : Fork g A} {F G : Plot (Fork g A)}
variable {S' T : Finset (Fork g A)} {z z' : Tag α ι × Tag α ι} {c : Tag α ι}
variable {H : Finset (Tag α ι × Tag α ι)}

namespace Fork

variable [Nonempty ι] [Fintype α] [Fintype ι]

def fixedCost (D b C h : ℕ) := (Short.price b h + Short.price b h*C*2)*((D*2+3)+(D*2+3))

theorem fixed_pairs (k : 1 ≤ K) (pack : Packing E (8*K+2) D) (cmp : Comparable p A K)
    (q : g.Due A P) (p : 2 ≤ b) (test : g.Test A (D*2) b C)
    (size : g.levels.card ≤ 2^h) (T : Finset (Fork g A)) :
    T.card ≤ fixedCost D b C h * ((T.image (pair P)).card + weight P) := by
  have v := count_image (few_pairs k pack cmp q T) (fun u _ => u.mem_levels)
    size (g.branches_valid P) (pair_limit k pack cmp q p test T)
  rw [image_id] at v
  apply v.trans
  conv_rhs => rw [fixedCost,mul_right_comm]
  apply Nat.mul_le_mul_right
  conv_rhs => rw [add_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.le_add_right ..))
    (by rw [mul_assoc (Short.price b h*C)]; exact Nat.mul_le_mul_left _ ((g.branches_cost P).trans
      (Nat.mul_le_mul_left _ (Nat.le_add_left ..))))

omit [Fintype α] in
theorem narrow (k : 1 ≤ K) (pack : Packing E (8*K+2) D)
    (cmp : Comparable p A K) (q : g.Due A P) (f : F.Uniform (grade P a)) :
    F.Narrow level place (D*2) := by
  intro u _ t _
  let T := F.row level place u t
  rcases T.eq_empty_or_nonempty with h|h
  · rw [show F.row level place u t = ∅ from h]; simp
  obtain ⟨z,z1⟩ := h
  obtain ⟨v,mv,v1,v2,_⟩ := Plot.mem_row.mp z1
  let e := (F.top u).edge
  let i := ref ((F.top u).name P a)
  have same (w : Fork g A) (n : w ∈ F.nodes) (r : F.top w = F.top u) (t1 : w.level ≤ t) :
      w.edge = e ∧ g.center (side a e) t w.key = g.center (side a e) t i := by
    have d := (same_edge (F.up n)).trans (congrArg edge r)
    have o := g.coarser t1 (g.loc P (g.active q w a))
    have y := ((identity q (F.up n) a).mpr (f w n)).trans
      (congrArg (name P a) r)
    change g.center (side a w.edge) t (ref (w.name P a)) = _ at o
    rw [y,d] at o
    exact ⟨d,o.symm⟩
  obtain ⟨e1,e2⟩ := same v mv v1 v2
  obtain ⟨V,r,s⟩ := g.sheet k pack cmp (e1 ▸ v.chosen : v.key ∈ A e) a t
  refine le_trans (card_le_card ?_) (card_image_le (f := Prod.mk e) |>.trans r)
  intro x mx
  obtain ⟨w,n,r1,t1,rfl⟩ := Plot.mem_row.mp mx
  obtain ⟨i1,i2⟩ := same w n r1 t1
  rw [place,i1]
  exact mem_image_of_mem _ (s _ (i1 ▸ w.chosen) (i2.trans e2.symm))

end Fork

end
end Voronoi.Endpoint
