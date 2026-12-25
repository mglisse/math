import Voronoi.MotionBound.Pack

/-!
# Passing from observations to the moving pair estimate
-/

namespace Voronoi.Exposure

open Finset Set Filter Exponent Exponent.Nearest Exponent.LiftedSlice Exponent.Count
open scoped Classical Topology
noncomputable section

namespace Flow.Single

variable {α : Type} {d q b n m k h J : ℕ} {S : Sample R3 (some d)}
variable {W V T : Finset S.label} {i j a c : S.label} {Y : Layout S} {X U : R3}
variable {s : S.label → Bool} {F : S.label → S.label → Prop} {r r' : Fin (S.k+2)}
variable {G : Log.Gate R3} {M : Log.Wall R3} {l u p z : ℝ} {L H : Fin b → ℝ}

variable {n₀ m₀ : ℕ}
open MovingPairs (Options)
open LinearSlice Log.Wall
variable {f : View} {B R : Fin b → ℝ} {w : Fin b → Finset S.label} {t : Fin b}

def required (n₀ d n m J : ℕ) := Fintype.card (Bool × Bool) * length n₀ d n m J + 1

def budget (n₀ m₀ d n m k J b : ℕ) :=
  16 * (Fintype.card (Bool × Bool)^b * bill n₀ m₀ d n m k J)

theorem moving {g : Fin k → R3} (ax : Axes k g) (active : ∀ i, Active S (g i))
    (supply : PlaneCuts.Supply n₀ m₀) (paths : Paths n) (codes : Log.Gate.Codes R3 m)
    (top : 2^Budget.levels S.n ≤ Towers.tower J)
    (many : required n₀ d n m J ≤ b) (pos : ∀ t, 0 ≤ L t) (cap : ∀ t, L t ≤ R t)
    (sep : ∀ ⦃t u⦄, t < u → 100*R t < L u)
    (w : ∀ ⦃x y⦄, F x y → Moves S L R x y) :
    Sparse univ F q (budget n₀ m₀ d n m k J b) := by
  have pb : 0 < b := (Nat.succ_pos _).trans_le many
  have diff ⦃x y⦄ (e : F x y) : S.color x ≠ S.color y := by
    obtain ⟨_,e,_⟩ := w e ⟨0,pb⟩
    exact e.ne_color
  refine Sample.by_roles diff ?_
  intro c d' ne
  let C := fun r i x y => Observation S (signs S c r) x y (L i) (R i)
  refine Sparse.steps (m:=length n₀ d n m J) C many ?_ ?_
  · intro x y g i
    obtain ⟨W,a,h⟩ := w g.2.2 i
    obtain ⟨p,l⟩ := side_exists ((S.L x).station (S.X W))
    obtain ⟨q,r⟩ := side_exists ((S.L y).station (S.X W))
    refine ⟨(p,q),W,a,h,?_,?_⟩
    · rwa [signs,if_pos g.1]
    · rwa [signs,if_neg (show S.color y ≠ c by rw [g.2.1]; exact ne.symm)]
  intro r t
  let u := Count.tail t
  have start := (pos (t 0)).trans (cap _)
  have scales : Scales (L ∘ u) (R ∘ u) :=
    ⟨fun i => (mul_nonneg (by norm_num) start).trans_lt (sep (first_tail t i)),
      fun _ => cap _,fun _ _ lt => sep (u.strictMono lt)⟩
  refine pack (J:=J) (s:=signs S c r) ax active supply ⟨ne,fun _ _ g => ⟨g.1.1,g.1.2.1⟩⟩
    paths codes (Budget.levels_large S.n).le top scales ?_
  intro x y g
  obtain ⟨W,_,a,_⟩ := g.2 0
  have off (i) (m : i = x ∨ i = y) : ‖(S.L i).p‖ ≤ R (t 0) :=
    LinearSlice.offset (X:=S.X W) (pow_le_pow_left₀ (norm_nonneg _) (a i m).2 2) start
  exact ⟨fun i => (mul_le_mul_of_nonneg_left (off x (.inl rfl)) (by norm_num)).trans_lt
      (sep (first_tail t i)),
    fun i => (mul_le_mul_of_nonneg_left (off y (.inr rfl)) (by norm_num)).trans_lt
      (sep (first_tail t i)),fun i => g.2 i.succ⟩

end Flow.Single

end
end Voronoi.Exposure
