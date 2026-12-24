import Voronoi.Gate.Sorted

/-!
# Combining the two sources of information on a short pair
-/

namespace Voronoi.Gate

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {depth₀ : ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y z : S.label}
variable {N O Z X Y U : R3} {d r c θ τ ε δ σ A B C D E T K M R ρ κ η J L : ℝ}
variable {n l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ}
variable {a t : Finset S.label → ℝ} {I : Finset (Finset S.label)}
open Breadth Paths ShortPairs
variable {e e' : Bool} {B₁ B₂ : Site R3} {D₀ : R3} {α β γ : ℝ}
open Tickets
variable {R₀ : Trio (Finset S.label) S.label}
open SpatialTree Voronoi.Plot
variable {p : Plot.Parameters χ} {o : ℤ}
variable {f : Model S p} {g : Canopy.Net R3}
variable {s : Scene f} {j₀ j₁ : ℤ}
variable {w w' : s.Cell → ℕ} {F n₁ n₂ D₁ D₂ : ℕ}
variable {B₀ : Stations.Data S.label} {π : ℕ → ℕ} {M₀ D₃ : ℕ}
variable {q₁ : Finset S.label → s.Cell} {d₁ : Finset S.label → ℝ}
variable {V : Motion χ}
open Plot.Model
local notation "D₀[" i "]" => Model.diam (S:=S) i
variable {E₀ : Finset (S.label × S.label)} {A₀ : Fin n → E₀ → Finset S.label}
variable {r₀ r₁ : Fin n} {a₀ a₁ : ↥E₀}
open Dial
variable {h N L₀ K₀ B k : ℕ} {u v : ℕ → ℕ}
variable {r₁' : Finset S.label → s.Cell} {J₁ : Finset (Finset S.label)}
variable {name : Finset S.label → ℕ}

def split (n m : ℕ) := (m+Revisits.smaller n m*6)*2

theorem joined (z : Task p h n m) (c : Gain.Paid p h n) (eq : levels S.n = h)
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
end Voronoi.Gate
