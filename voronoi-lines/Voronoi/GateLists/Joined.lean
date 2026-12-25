import Voronoi.GateLists.Sorted

/-!
# The two alternatives of the remaining task
-/

namespace Voronoi.GateLists

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder Breadth Paths SpatialTree Tier Plot Tickets
open scoped Classical
noncomputable section

variable {d n m b h L J k q j F N : ℕ} {S : Sample R3 (some d)}
variable {C K G H R c ε η δ : ℝ} {a a' : ℕ → ℕ} {e : Bool} {i i' : Finset S.label}
variable {p : Plot.Parameters (some d)} {f : Plot.Model S p} {s : Plot.Scene f}
variable {w w' : s.Cell → ℕ} {u v r : Finset S.label → s.Cell} {D₁ : Finset S.label → ℝ}
variable {I I₁ : Finset (Finset S.label)} {r₁' : Finset S.label → s.Cell}
variable {K₀ D₂ n₀ : ℕ} {name : Finset S.label → ℕ} {best : Finset S.label → Finset S.label}
open Gate (Bundle Task Records split fine cost)

theorem joined (z : Task p h n m) (c : GainRows.Paid p h n) (eq : levels S.n = h)
    (o : Branches.Traversal w) (a : Needle.Prices S f.t f.R n)
    (u : Shelter.Clean f) (l : 1 ≤ n) (sub : I ⊆ S.M)
    (r : Records s I r₁' h K₀ n) :
    I.card ≤ K₀*split n m := by
  rw [split,← mul_assoc,mul_add,← mul_assoc K₀ _ 6]
  apply (Peak.split f I).pay
  rintro J j _ (x|x)
  · have g := r.sub j
    exact (z s eq u J K₀ ⟨j.trans sub,g.single,g.long,
      .inr ⟨x,_,fun _ y => ⟨g.low _ y,g.last _ y⟩,g.short⟩⟩).trans (Nat.le_add_right ..)
  apply le_trans _ (Nat.le_add_left _ _)
  obtain ⟨name,names,count⟩ := Mast.names (s:=s) (j.trans sub) x (q:=r₁')
    fun _ y => ⟨r.low _ (j y),r.last _ (j y)⟩
  apply (Mast.sorted names).pay
  exact fun _ k _ y => sorted z c eq o a u l y
    ((units_sub k _ _).trans (count.trans ((units_sub j _ _).trans r.short))) (r.sub (k.trans j))

end
end Voronoi.GateLists
