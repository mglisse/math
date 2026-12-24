import Voronoi.Strides.Rows

/-!
# Ordering incident pairs after keeping alternate steps
-/

namespace Voronoi.Strides

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {a t : Finset S.label → ℝ}
open Breadth Paths
open ContactOrder hiding value
open Stations
variable {b : Frame R3} {e e' : Bool} {B₁ B₂ : Site R3} {D₀ : R3} {α β γ : ℝ}

def step (r : Fin n) : Fin (2*n) := ⟨2*r.val, by omega⟩
def mid (r : Fin n) : Fin (2*n) := ⟨2*r.val+1, by omega⟩

theorem between {i j : Fin n} (lt : i < j) : step i < mid i ∧ mid i < step j := by
  simp only [step,mid,Fin.mk_lt_mk]
  omega

variable {A₀ : Fin (2*n) → S.label → S.label → Finset S.label}
variable {r r' : Fin n} {f : ℕ → ℕ}

namespace Rows

variable (q : Rows S s ε t F A₀) (p : Setup c ε η J)
    (g : Group S c J a t)
    (ls : ∀ r ⦃x y⦄, F x y → Predicts S b t (A₀ r x y) x e)
    (rs : ∀ r ⦃x y⦄, F x y → Predicts S b t (A₀ r x y) y e')

include q g ls in
theorem left (l : r < r') (h : F x y) (v : F x z) :
    Move S (Angular.axes b e) (t (A₀ (step r) x y)) (A₀ (step r) x y) x
      (A₀ (step r') x z) x := by
  have p := q.hit (step r) h
  have u := q.hit (mid r) v
  have w := q.hit (step r') v
  obtain ⟨l₁,l₂⟩ := between l
  let i := A₀ (step r) x y
  let j := A₀ (mid r) x z
  let D := max (S.d i) (20*s)
  let R := S.r j*S.d i^2/D^2
  have d : 0 < D := (S.positive_d _ p.mem).trans_le (le_max_left _ _)
  have f₁ : Range S i j x D R :=
    ⟨p.mem,p.left,u.mem,u.left,le_max_left _ _,le_max_of_le_right (by
      linarith only [norm_sub_le (S.Q j x) (S.Q i x),
        (q.ball (step r) h).1,(q.ball (mid r) v).1]),div_mul_cancel₀ _ (sq_pos_of_pos d).ne'⟩
  have f₂ := (ls _ v).close u.mem u.left _ w.mem w.left
    (q.jump l₂ v).left (q.jump l₂ v).turn₁
  have d₀ := join f₁ (ls _ h) f₂ (g.pt _ p.mem) (q.gap l₁ h v)
  exact d₀.replace p.mem u.mem w.mem (q.same l₂ v)
    (by simpa using (g.pt _ p.mem).le) (by simpa using (g.pt _ u.mem).le)

include q p g rs in
theorem right (l : r < r') (h : F x y) (v : F z y) :
    Move S (Angular.axes b e') (t (A₀ (step r) x y)) (A₀ (step r) x y) x
      (A₀ (step r') z y) z := by
  obtain ⟨l₁,l₂⟩ := between l
  exact Strides.compare g.toMeasurements (q.hit _ h) (q.hit (mid r) v) (q.hit _ v)
    (rs _ h) (rs _ v) (le_max_left _ _) (q.stay h v) (q.jump l₂ v).right
    (q.jump l₂ v).rise (q.jump l₂ v).turn₂ (q.gap l₁ h v)
    (q.chord p g.toMeasurements _ _ h h) (q.chord p g.toMeasurements _ _ v v)

include q p g ls rs in
theorem angular (test : AngleTest (χ:=χ) c n f) (k : ℕ) :
    Sparse univ F k (f (levels S.n)) := by
  have size (i) (mi : i ∈ S.M) : S.d i ≤ t i := by
    rw [g.size _ mi]
    exact mul_le_of_le_one_right (g.pt _ mi).le (by linarith only [g.small _ mi,p.cap])
  have u : First S (Angular.axes b e) c ε η J s t F (fun r : Fin n => A₀ (step r)) := by
    refine ⟨p,g.dir,g.cap,size,q.sides,fun _ _ _ l => q.pin _ l,?_,?_⟩
    · intro r r' l x y h
      exact q.same ((between l).1.trans (between l).2) h
    intro r r' l x y z h v
    have m := (q.hit (step r) h).mem
    exact (q.left g ls l h v).ordered m (g.pt _ m) p.tiny p.pos le_rfl
  refine u.both test ?_ k
  intro r r' l x y z h v
  have m := (q.hit (step r) h).mem
  have w := (q.left g ls l h h).agree (q.right p g rs l h h) m (g.pt _ m)
  rw [w]
  exact (q.right p g rs l h v).ordered m (g.pt _ m) p.tiny p.pos le_rfl

end Rows

end
end Voronoi.Strides
