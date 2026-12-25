import Voronoi.MovingPairs.Pack
import Voronoi.Movers.Signs
import Voronoi.Orders.Density

/-!
# Selecting common station signs
-/

namespace Voronoi.MovingPairs

open Finset LinearSlice Exponent Nearest LiftedSlice Log.Wall Reach Exponent.Count Short
open scoped Classical
noncomputable section

variable {α β : Type} {b n m k q l h J : ℕ}
variable {X Y P Q U W D : R3} {p a z H r t : ℝ} {M : Site R3}
variable {A : α → Site R3} {V : Finset α} {s : α → Bool} {i j c d : α}
variable {f : View}
variable {F T : α → α → Prop} {left : α → Prop} {L R B : Fin b → ℝ}
variable {n₀ m₀ : ℕ}

open Movers (meets direction signs)

variable [Fintype α] [DecidableEq α]

def required (n₀ n m J : ℕ) := Fintype.card (Bool × Bool) * length n₀ n m J + 1

def price (n₀ m₀ n m d J b : ℕ) := Fintype.card (Bool × Bool)^b * bill n₀ m₀ n m d J

theorem moving {d : ℕ} {g : Fin d → R3} (ax : Axes d g)
    (supply : PlaneCuts.Supply n₀ m₀) (paths : Paths n) (codes : Log.Gate.Codes R3 m) (sk : Skew A)
    (size : (Fintype.card α)^4 ≤ 2^h) (c : 2^h ≤ Towers.tower J)
    (many : required n₀ n m J ≤ b)
    (lr : ∀ ⦃i j⦄, F i j → left i ∧ ¬left j)
    (pos : ∀ t, 0 ≤ L t) (cap : ∀ t, L t ≤ R t)
    (gaps : ∀ ⦃t u⦄, t < u → 100*R t < L u)
    (w : ∀ ⦃i j⦄, F i j → ∀ t, meets A i j (L t) (R t)) :
    Sparse univ F q (price n₀ m₀ n m d J b) := by
  let C := fun r i x y => ∃ X, Log.Occurs A univ (direction left r) x y X (L i ^ 2) (R i ^ 2)
  refine Sparse.steps (m:=length n₀ n m J) C many ?_ ?_
  · intro x y g i
    exact signs (lr g).1 (lr g).2 (pos i) (w g i)
  intro r t
  let u := Count.tail t
  have start := (pos (t 0)).trans (cap _)
  have scales : Scales (L ∘ u) (R ∘ u) :=
    ⟨fun i => (mul_nonneg (by norm_num) start).trans_lt (gaps (first_tail t i)),
      fun _ => cap _,fun _ _ lt => gaps (u.strictMono lt)⟩
  refine pack (J:=J) (s:=direction left r) (V:=univ) (left:=left)
    ax supply paths codes sk size c (fun _ _ v => lr v.1) scales ?_
  intro x y z
  obtain ⟨X,p⟩ := z.2 0
  exact ⟨fun i => (mul_le_mul_of_nonneg_left (offset p.left.2 start) (by norm_num)).trans_lt
      (gaps (first_tail t i)),
    fun i => (mul_le_mul_of_nonneg_left (offset p.right.2 start) (by norm_num)).trans_lt
      (gaps (first_tail t i)),fun i => z.2 i.succ⟩

end
end Voronoi.MovingPairs
