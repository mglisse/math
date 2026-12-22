import Voronoi.Bundle.Word

/-!
# Common steps of a single type
-/

namespace Voronoi.Bundle

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v : S.label}
variable {N T X Y U V : R3} {a b d m r s c θ τ ε δ σ h A B C D E H K M R : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {f g : ℕ → ℕ} {w : Finset S.label → ℝ}

variable {α : Type} [Fintype α]
variable {A₀ : Series S w (n+2) K}

def length (V : Motion χ) (P : Angles χ) (m : ℕ) :=
  m*(V.need+(P.atQ 0).b+2)+1

def price (V : Motion χ) (P : Angles χ) (m n h : ℕ) :=
  m^n * (V.price V.need h + P.labels h)

theorem slow (V : Motion χ) (P : Angles χ) (m n : ℕ) :
    Slow (price V P m n) :=
  (Slow.const _).mul ((V.slow _).add P.slow)

abbrev Keys (α : Type) := Option (Bool × α)

def step (A₀ : Series S w (n+2) K) (c : ℝ) (L : Choice S α)
    (e : Keys α) (t : Fin n) (x y : S.label) :=
  ∃ i ∈ A₀.part (innerStep t), match e with
  | none => moved S w c i x y
  | some (true,z) => L z i x y
  | some (false,z) => L z i y x

theorem Rule.count {L : Choice S α} {J : S.label → S.label → Prop} (d₀ : Rule P A₀ c R L J)
    (V : Motion χ) (q : ℕ) (many : length V P (Fintype.card (Keys α)) ≤ n) :
    Sparse univ J q (price V P (Fintype.card (Keys α)) n (levels S.n)) := by
  let m := V.need + (P.atQ 0).b + 2
  have b : Fintype.card (Keys α)*m < n := many
  refine Sparse.steps (step A₀ c L) b ?_ ?_
  · intro x y g t
    obtain ⟨i,h,l⟩ := d₀.pass t g
    rcases l with a|⟨z,a⟩|⟨z,a⟩
    · exact ⟨none,i,h,a⟩
    · exact ⟨some (true,z),i,h,a⟩
    exact ⟨some (false,z),i,h,a⟩
  intro tag z
  let a := fun i : Fin (m+1) => innerStep (z i)
  have mono {k : ℕ} (h : k ≤ m+1) :
      StrictMono (fun t : Fin k => a (Fin.castLE h t)) :=
    fun _ _ lt => next (z.strictMono (show Fin.castLE h _ < Fin.castLE h _ from lt))
  rcases tag with _|⟨v,u⟩
  · have l : V.need ≤ m+1 := by unfold m; omega
    refine (d₀.motion V _ (mono l) ?_).grow (Nat.le_add_right _ _)
    intro x y g t
    exact g.2 (Fin.castLE l t)
  have l : (P.atQ 0).b+2 ≤ m+1 := by unfold m; omega
  cases v
  · let G (x y) := J y x ∧ ∀ t, step A₀ c L (some (false,u)) (z t) y x
    have e : Sparse univ G q (P.labels (levels S.n)) :=
      d₀.trial u _ (mono l) fun _ _ g t => g.2 (Fin.castLE l t)
    exact (e.grow (Nat.le_add_left _ _)).reorder fun _ _ g => .inr g
  refine (d₀.trial u _ (mono l) ?_).grow (Nat.le_add_left _ _)
  intro x y g t
  exact g.2 (Fin.castLE l t)

theorem sizes (p : 0 < c) (a : c ≤ 1) (l : 0 < d) (z : d ≤ r)
    (sum : 6*c*r ≤ s+m) (tri : m ≤ s+d) (tiny : s ≤ c^2/10*r) :
    c*r ≤ d ∧ s ≤ c/10*d ∧ 4*c*d ≤ m := by
  have q₀ := mul_pos p (l.trans_le z)
  have w := mul_le_mul_of_nonneg_right a q₀.le
  have g : c*r ≤ d := by linarith only [q₀,w,sum,tri,tiny]
  exact ⟨g,by linarith only [tiny,mul_le_mul_of_nonneg_left g p.le],
    by linarith only [sum,tiny,w,q₀,mul_le_mul_of_nonneg_left z p.le]⟩

theorem width_of (s₀ : S.Hit i x y) : ‖S.Q i y‖ ≤ ‖S.Q i x‖+S.d i := by
  have a := (S.s.mark i s₀.mem).spread y s₀.right x s₀.left
  change dist (S.Q i y) (S.Q i x) ≤ S.d i at a
  rw [dist_eq_norm] at a
  linarith only [a,norm_le_norm_sub_add (S.Q i y) (S.Q i x)]

theorem admit {α : Type} {L : Choice S α}
    (p : 0 < c) (a : c ≤ 1) (w₀ : S.d i ≤ w i)
    (bound : ∀ z ∈ i, ‖S.Q i z‖ ≤ 201*w i) (g : S.Hit i x y)
    (r₀ : F x y) (flip : ∀ ⦃u v⦄, F u v → F v u)
    (sum : 6*c*w i ≤ ‖S.Q i x‖+‖S.Q i y‖)
    (give : ∀ ⦃u v⦄, F u v → S.Hit i u v → c*w i ≤ S.d i →
      ‖S.Q i u‖ ≤ c/10*S.d i → 4*c*S.d i ≤ ‖S.Q i v‖ → ∃ z, L z i u v) :
    moved S w c i x y ∨ (∃ z, L z i x y) ∨ ∃ z, L z i y x := by
  by_cases l : ‖S.Q i x‖ ≤ c^2/10*w i
  · obtain ⟨m,h,b⟩ := sizes p a (S.positive_d i g.mem) w₀ sum (width_of g) l
    exact .inr (.inl (give r₀ g m h b))
  by_cases r : ‖S.Q i y‖ ≤ c^2/10*w i
  · rw [add_comm _ ‖S.Q i y‖] at sum
    obtain ⟨m,h,b⟩ := sizes p a (S.positive_d i g.mem) w₀ sum (width_of g.symm) r
    exact .inr (.inr (give (flip r₀) g.symm m h b))
  refine .inl ⟨g,?_⟩
  intro z hz
  refine ⟨?_,bound z (g.mem_of hz)⟩
  rcases hz with rfl|rfl
  · exact le_of_not_ge l
  exact le_of_not_ge r

theorem pose (p : c ≤ 1) (g : S.Hit i x y)
    (r₀ : 201*S.d i < S.r i) (tiny : ‖S.Q i x‖ ≤ c/10*S.d i) : Pose S i := by
  have d := S.positive_d i g.mem
  have l := mul_le_mul_of_nonneg_right p d.le
  have a : ‖S.X i - S.Q i x‖ = S.r i := (S.s.mark _ g.mem).radius _ g.left
  refine ⟨g.mem,by linarith only [tiny,l,d,r₀,a,norm_sub_le (S.X i) (S.Q i x)],?_⟩
  intro z hz
  have u : dist (S.Q i z) (S.Q i x) ≤ S.d i := (S.s.mark _ g.mem).spread _ hz _ g.left
  rw [dist_eq_norm] at u
  linarith only [u,tiny,d,l,norm_le_norm_sub_add (S.Q i z) (S.Q i x)]

end
end Voronoi.Bundle
