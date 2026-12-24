import Voronoi.Sheets.Fixed

/-!
# Putting the two forest estimates together
-/

namespace Voronoi.Sheets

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
open Tables
variable {H : S.label × S.label → Finset (Node f)} {p q : ↥S.M → Node f}
variable {L : ℕ} {Y : R3} {g : ℕ → ℕ}

def factor (n D L : ℕ) := 3*Scopes.price (n*12) D + L + 10

def expense (m h K G : ℕ) :=
  2*(Portions.toll m h K (Orders.density G) 1+K)+2

theorem toll_le (n D m h K G L : ℕ) :
    toll n D m h K G L + 1 ≤ factor n D L * expense m h K G := by
  unfold toll factor expense Tables.cost Scopes.toll Portions.toll
  generalize Scopes.price (n*12) D = w
  generalize Heavy.cost m h = z
  generalize Orders.density G = v
  ring_nf
  omega

theorem expense_small {w : ℕ → ℕ} (a : Repetition.Small w) (d : Slow g) (m : ℕ) :
    Repetition.Small (fun h => expense m h (w h) (g h)) :=
  ((Repetition.Small.const 2).mul ((Portions.small m 1 a
    (Repetition.Small.costs d.density)).add a)).add (Repetition.Small.const 2)

variable {c ε η J : ℝ} {P : Angles χ}

def Ready (S : Sample R3 χ) (c J : ℝ) (n L : ℕ) :=
  ∃ a t b x y z w Y, Page S a t n b x y z ∧ Paths.Group S c J a t ∧
    Travel.Cap S Y ∧ Fixed S a b w ∧ Returns S univ b x y L

theorem count (V : Motion χ) (p₀ : Rising.Units P c ε η J 1) :
    ∃ D h, Repetition.Small h ∧ ∀ n L, Guard.Pays (χ:=χ) (fun S => Ready S c J n L)
      (fun r => factor n D L*h r) := by
  obtain ⟨f,s,d⟩ := Powers.by_paths V p₀
  obtain ⟨w,u,q⟩ := Precision.bound (χ:=χ)
  obtain ⟨m,g,l,cost⟩ := Rungs.count V
  obtain ⟨D,pack⟩ := Spatial.packing R3 3
  refine ⟨D,_,(expense_small u l (m+1)).mul s,?_⟩
  rintro n L S ⟨a,t,b,x,y,z,r,Y,T,G,C,H,B⟩
  have v := carry T (fixed T H q) pack cost C B
  refine (d S a t _ G v).trans (Nat.mul_le_mul_left _ ?_)
  dsimp only
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ (toll_le ..)

end
end Voronoi.Sheets
