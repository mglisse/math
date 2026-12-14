import Voronoi.LinearSlice.Pack
import Voronoi.Short.Resources

/-!
# The moving-feet estimate with a loss smaller than every log power
-/

namespace Voronoi.LinearSlice

open Exponent Nearest LiftedSlice Log.Wall Reach Finset Exponent.Count Short
open scoped Classical
noncomputable section

variable {α β : Type} {b n m k q l h : ℕ}
variable {X Y P Q U W D : R3} {p a z H r t : ℝ} {M : Site R3}
variable {A : α → Site R3} {V : Finset α} {s : α → Bool} {i j c d : α}
variable {f : View}
variable {F T : α → α → Prop} {left : α → Prop} {L R B : Fin b → ℝ}

def required (n m : ℕ) := Fintype.card (Bool × Bool) * length n m + 1
def budget (n m d b h : ℕ) := 16 * (Fintype.card (Bool × Bool)^b * bill n m d h)

theorem offset (b : ‖M.foot X‖^2 ≤ z^2) (p : 0 ≤ z) : ‖M.p‖ ≤ z := by
  apply le_of_sq_le_sq _ p
  rw [Site.foot,Site.station_norm] at b
  linarith only [b,sq_nonneg (M.station X)]

variable {S : Sample R3} {G : S.label → S.label → Prop}

theorem moving {d : ℕ} {g : Fin d → R3} (ax : Axes d g)
    (paths : Paths n) (codes : Log.Gate.Codes R3 m)
    (many : required n m ≤ b) (pos : ∀ t, 0 ≤ L t) (cap : ∀ t, L t ≤ R t)
    (gaps : ∀ ⦃t u⦄, t < u → 100*R t < L u)
    (w : ∀ ⦃x y⦄, G x y → Moves S L R x y) :
    Sparse univ G q (budget n m d b (Budget.levels S.n)) := by
  have pb : 0 < b := (Nat.succ_pos _).trans_le many
  have diff ⦃x y⦄ (e : G x y) : S.color x ≠ S.color y := by
    obtain ⟨_,e,_⟩ := w e ⟨0,pb⟩
    exact e.ne_color
  refine Sample.by_roles diff ?_
  intro c d' ne
  let V := Log.Sweep.patch S c d'
  let C := fun r i x y => ∃ X, Log.Occurs S.L V (signs S c r) x y X (L i ^ 2) (R i ^ 2)
  refine Sparse.steps (m:=length n m) C many ?_ ?_
  · intro x y g i
    exact Log.Sweep.signs_for _ g.1 g.2.1 ne (pos i) (w g.2.2 i)
  intro r t
  let u := Count.tail t
  have start := (pos (t 0)).trans (cap _)
  have scales : Scales (L ∘ u) (R ∘ u) :=
    ⟨fun i => (mul_nonneg (by norm_num) start).trans_lt (gaps (first_tail t i)),
      fun _ => cap _,fun _ _ lt => gaps (u.strictMono lt)⟩
  refine pack (s:=signs S c r) (V:=V) (left:=fun x => S.color x = c)
    ax paths codes S.skew (Budget.levels_large S.n).le ?_ scales ?_
  · intro x y g
    exact ⟨g.1.1,fun e => ne (e.symm.trans g.1.2.1)⟩
  · intro x y g
    obtain ⟨X,p⟩ := g.2 0
    exact ⟨fun i => (mul_le_mul_of_nonneg_left (offset p.left.2 start) (by norm_num)).trans_lt
        (gaps (first_tail t i)),
      fun i => (mul_le_mul_of_nonneg_left (offset p.right.2 start) (by norm_num)).trans_lt
        (gaps (first_tail t i)),fun i => g.2 i.succ⟩

theorem motion : Nonempty Short.Motion := by
  obtain ⟨d,g,ax⟩ := axes
  obtain ⟨n,p⟩ := finite_paths
  obtain ⟨m,c⟩ := Log.Gate.codes
  exact ⟨required n m,budget n m d,
    fun _ => (Slow.const _).mul ((Slow.const _).mul (bill_slow n m d)),
    fun _ {_ _ _ _ _} => moving ax p c⟩

end
end Voronoi.LinearSlice
