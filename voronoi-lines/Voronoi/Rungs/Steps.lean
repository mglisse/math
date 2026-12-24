import Voronoi.Rungs.Run
import Voronoi.Travel.Local

/-!
# A graph of recurring short pairs
-/

namespace Voronoi.Rungs

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {a t : Finset S.label → ℝ}
open Breadth Paths
open Precision
variable {b₀' : Finset S.label → ℕ} {r₀ s₀ : ℕ} {T₀ U₀ : Finset S.label}
open ShortPairs
variable {b : Finset S.label → ℕ}
variable {f : Frame R3} {s₁ : Bool}
open Midpoints
variable {o : Bool}
open Synchrony
variable {q : ℕ} {I : Fin n → Finset S.label → S.label → S.label → Prop}

def From (S : Sample R3 χ) (a : Finset S.label → ℝ)
    (i j : Finset S.label) (x y v : S.label) :=
  10^8*S.r i ≤ S.r j ∧ ∃ D B, Pair S a i j x y v D B

/-- Only observations on edges with a common end need to be compared.
The third line can change freely. -/
structure Board (S : Sample R3 χ) (a : Finset S.label → ℝ)
    (I : Fin n → Finset S.label → S.label → S.label → Prop) : Prop where
  hit : ∀ ⦃t i x y⦄, I t i x y → S.Hit i x y
  first : ∀ ⦃t u⦄, t < u → ∀ ⦃i j x y v⦄, I t i x y → I u j x v → From S a i j x y v
  second : ∀ ⦃t u⦄, t < u → ∀ ⦃i j x y v⦄, I t i x y → I u j v y → From S a i j y x v

def Predict (S : Sample R3 χ) (i : Finset S.label) (x y : S.label) (o : Bool) :=
  Travel.orient o (inner ℝ (S.L y).u (S.Q i y-S.Q i x)) ≤ 0

theorem predict (S : Sample R3 χ) (i : Finset S.label) (x y : S.label) :
    ∃ o, Predict S i x y o := by
  rcases le_total (inner ℝ (S.L y).u (S.Q i y-S.Q i x)) 0 with h|h
  · exact ⟨true,h⟩
  exact ⟨false,neg_nonpos.mpr h⟩

theorem From.run (e : From S a i j x y v) (p : Predict S i x y o) :
    Travel.Advance S i j x o (ShortPairs.length S i x y) := by
  obtain ⟨h,_,_,w⟩ := e
  exact w.run h p

variable {signs : Bool → Bool}

theorem setup (b : Board S a I) (same : Travel.SameSide F)
    {r : Fin m ↪o Fin n} {J : Ribbon.Rows S F m}
    (obs : ∀ t e, I (r t) (J t e) e.val.1 e.val.2)
    (left : ∀ t e, Predict S (J t e) e.val.1 e.val.2 (signs false))
    (right : ∀ t e, Predict S (J t e) e.val.2 e.val.1 (signs true)) :
    Travel.SetUp S signs F J (fun t e => ShortPairs.length S (J t e) e.val.1 e.val.2) := by
  refine ⟨same,fun t e => b.hit (obs t e),fun t e => length_pos (b.hit (obs t e)),?_,?_⟩
  · intro t e c d
    have u := length_pos (b.hit (obs t e))
    cases c <;> cases d <;> simp only [Travel.label,Bool.false_eq_true,if_false,if_true,
      sub_self,norm_zero,ShortPairs.length] <;> first | exact u.le | exact le_rfl | exact
      (norm_sub_rev ..).le
  intro t u lt e f c h
  obtain ⟨l,v,w⟩ := same (Travel.on_edge e c) h
  have eq : l = c := by
    have z := (b.hit (obs t e)).ne
    cases l <;> cases c <;> first | rfl | exact False.elim (z v) | exact False.elim (z v.symm)
  subst l
  cases c
  · change f.val.1 = e.val.1 at w
    have y := obs u f
    rw [w] at y
    exact (b.first (r.strictMono lt) (obs t e) y).run (left t e)
  change f.val.2 = e.val.2 at w
  have y := obs u f
  rw [w] at y
  rw [length_comm]
  exact (b.second (r.strictMono lt) (obs t e) y).run (right t e)

end
end Voronoi.Rungs
