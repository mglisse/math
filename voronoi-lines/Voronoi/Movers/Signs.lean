import Voronoi.Movers.Pack
import Voronoi.LinearSlice.Motion

/-!
# Strict witnesses and station signs
-/

namespace Voronoi.Movers

open LinearSlice Exponent Nearest LiftedSlice Log.Wall Reach Finset Exponent.Count Short
open scoped Classical
noncomputable section

variable {α β : Type} {b n m k q l h J : ℕ}
variable {X Y P Q U W D : R3} {p a z H r t : ℝ} {M : Site R3}
variable {A : α → Site R3} {V : Finset α} {s : α → Bool} {i j c d : α}
variable {f : View}
variable {F T : α → α → Prop} {left : α → Prop} {L R B : Fin b → ℝ}


variable [Fintype α] [DecidableEq α]

def meets (A : α → Site R3) (i j : α) (a z : ℝ) :=
  ∃ X, Exact A {i,j} X ∧ ‖(A i).foot X‖ ∈ Set.Icc a z ∧ ‖(A j).foot X‖ ∈ Set.Icc a z

def direction (left : α → Prop) (s : Bool × Bool) (x : α) :=
  if left x then s.1 else s.2

theorem signs (l : left i) (r : ¬left j) (p : 0 ≤ a) (w : meets A i j a z) :
    ∃ s, ∃ X, Log.Occurs A univ (direction left s) i j X (a^2) (z^2) := by
  obtain ⟨X,u,e,f⟩ := w
  obtain ⟨b,v⟩ := side_exists ((A i).station X)
  obtain ⟨c,w⟩ := side_exists ((A j).station X)
  refine ⟨(b,c),X,⟨mem_univ _,mem_univ _,fun t => r (t ▸ l),u.tie (by simp) (by simp),
    fun k _ x y => u.strict (by simp) (by simp [x,y]),?_,?_⟩,?_,?_⟩
  · simpa only [direction,if_pos l] using v
  · simpa only [direction,if_neg r] using w
  · exact ⟨pow_le_pow_left₀ p e.1 _,pow_le_pow_left₀ (norm_nonneg _) e.2 _⟩
  exact ⟨pow_le_pow_left₀ p f.1 _,pow_le_pow_left₀ (norm_nonneg _) f.2 _⟩

def required (n m J : ℕ) := Fintype.card (Bool × Bool) * length n m J + 1

def price (n m d J b h : ℕ) := Fintype.card (Bool × Bool)^b * bill n m d J h

theorem moving {d : ℕ} {g : Fin d → R3} (ax : Axes d g)
    (paths : Paths n) (codes : Log.Gate.Codes R3 m) (sk : Skew A)
    (size : (Fintype.card α)^4 ≤ 2^h) (many : required n m J ≤ b)
    (lr : ∀ ⦃i j⦄, F i j → left i ∧ ¬left j)
    (pos : ∀ t, 0 ≤ L t) (cap : ∀ t, L t ≤ R t)
    (gaps : ∀ ⦃t u⦄, t < u → 100*R t < L u)
    (w : ∀ ⦃i j⦄, F i j → ∀ t, meets A i j (L t) (R t)) :
    Sparse univ F q (price n m d J b h) := by
  let C := fun r i x y => ∃ X, Log.Occurs A univ (direction left r) x y X (L i ^ 2) (R i ^ 2)
  refine Sparse.steps (m:=length n m J) C many ?_ ?_
  · intro x y g i
    exact signs (lr g).1 (lr g).2 (pos i) (w g i)
  intro r t
  let u := Count.tail t
  have start := (pos (t 0)).trans (cap _)
  have scales : Scales (L ∘ u) (R ∘ u) :=
    ⟨fun i => (mul_nonneg (by norm_num) start).trans_lt (gaps (first_tail t i)),
      fun _ => cap _,fun _ _ lt => gaps (u.strictMono lt)⟩
  refine pack (J:=J) (s:=direction left r) (V:=univ) (left:=left)
    ax paths codes sk size (fun _ _ v => lr v.1) scales ?_
  intro x y z
  obtain ⟨X,p⟩ := z.2 0
  exact ⟨fun i => (mul_le_mul_of_nonneg_left (offset p.left.2 start) (by norm_num)).trans_lt
      (gaps (first_tail t i)),
    fun i => (mul_le_mul_of_nonneg_left (offset p.right.2 start) (by norm_num)).trans_lt
      (gaps (first_tail t i)),fun i => z.2 i.succ⟩

end
end Voronoi.Movers
