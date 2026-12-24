import Voronoi.AngularTest.Earlier

/-!
# Using alternate small readings to test a recurring graph
-/

namespace Voronoi.AngularTest

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

open Breadth Paths ShortPairs Tickets SpatialTree Voronoi.Plot Plot.Model Dial Rings
variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y z : S.label}
variable {N O Z X Y U : R3} {d r c θ τ ε δ σ A B C D E T K M R ρ κ η J L H : ℝ}
variable {n m h q F : ℕ} {P : Angles χ}
variable {I I₁ : Finset (Finset S.label)} {p : Plot.Parameters χ} {f : Model S p}
variable {e e' big : Bool} {b : Option Bool} {κ₁ : Type} {tag : Finset S.label → κ₁}
variable {E₀ : Finset (S.label × S.label)} {A₀ : Fin n → E₀ → Finset S.label}
variable {r₀ r₁ : Fin n} {a₀ a₁ : ↥E₀}
variable {G : Departure.Gauge}
variable {u : Test p}
open Bend (Big Both reach)

def even (w : 2*m ≤ n) (i : Fin m) : Fin n := ⟨2*i.val,by omega⟩
def odd (w : 2*m ≤ n) (i : Fin m) : Fin n := ⟨2*i.val+1,by omega⟩

theorem earlier (t : 2*u.rows ≤ n) (w : Room u f I O H) (mk : k ∈ S.M)
    (v : I ⊆ S.M) (all : ∀ i ∈ I, Big f i) (a : Separated u f I)
    (mem : ∀ i x, A₀ i x ∈ I) (edge : ∀ i x, f.R.short (A₀ i x) = x.val)
    (low : ∀ i x, view f (normalAt f k) (A₀ i x) ≤ radius u f true (A₀ i x))
    (sep : ∀ i j, i < j → ∀ x y, u.A*radius u f true (A₀ i x) < error f true (A₀ j y)) :
    Timeline.Cheap E₀ (density (u.rate (levels S.n))) := by
  have b (i : Fin u.rows) (x) : Pair u f (normalAt f k) (A₀ (odd t i) x) (A₀ (even t i) x) := by
    refine pair ⟨v (mem ..),v (mem ..),all _ (mem ..),all _ (mem ..),
      (edge _ x).trans (edge _ x).symm⟩ a (mem ..) (mem ..) (low ..) (low ..) ?_
    have h : even t i < odd t i := Nat.lt_succ_self _
    apply lt_of_le_of_lt _ (sep _ _ h x x)
    have z := actual f true (v (mem (even t i) x))
    have d := u.one
    unfold radius
    exact (le_mul_of_one_le_left z.le (show 1 ≤ 1000*u.A by linarith)).trans
      (le_mul_of_one_le_left (by positivity) d)
  apply graph u (N:=normalAt f k) (O:=O) (H:=H) (norm_normal mk (role f mk false))
    (fun i => A₀ (odd t i))
  · intro i x
    have e := (b i x).read mk w (mem ..) (mem ..)
    rw [show f.R.x (A₀ (odd t i) x) = x.val.1 from congrArg Prod.fst (edge _ x),
      show f.R.y (A₀ (odd t i) x) = x.val.2 from congrArg Prod.snd (edge _ x)] at e
    exact e
  intro i j r x y
  have h : odd t i < even t j := Fin.lt_def.mpr (by unfold odd even; dsimp; omega)
  rw [←show f.R.x (A₀ (odd t i) x) = x.val.1 from congrArg Prod.fst (edge _ x),
    ←show f.R.x (A₀ (odd t j) y) = y.val.1 from congrArg Prod.fst (edge _ y)]
  exact ((mul_le_mul_of_nonneg_left (low _ _) u.pos.le).trans_lt (sep _ _ h x y)).trans
    (b j y).gain

end
end Voronoi.AngularTest
