import Voronoi.Chords.LongArms

/-!
# Both graph tests with unrestricted further winners
-/

namespace Voronoi.Chords

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse Bundle Copies
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N T X Y U V W O : R3} {a b d m r s c θ τ ε δ σ h t A B C D E H K M R : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {f g : ℕ → ℕ} {w : Finset S.label → ℝ}
variable {β : Type} [Fintype β] {π₀ : β → S.label} {name : S.label → S.label → β}

structure Tests (P : Angles χ) (c B K R : ℝ) extends Regular P c B K R where
  grid : RayGrid
  enough : margin (P.atQ 0).K ≤ R*base c^8

def trials (V : Motion χ) (P : Angles χ) := 10*fastRows V P

theorem need (V : Motion χ) (P : Angles χ) :
    4 ≤ trials V P ∧ (P.atQ 0).b+2 ≤ trials V P := by
  unfold trials fastRows spanRows
  omega

namespace Tests
variable (d : Tests P c B K R) (V : Motion χ)

def rows := d.grid.many (trials V P)
def branch (h : ℕ) := (d.cost h+density (fastFee V P h))*d.grid.cost (trials V P)

theorem slow_branch : Slow (d.branch V) :=
  (d.slow.add (fast_slow V P).density).mul (Slow.const _)

variable {W₀ : Table S (d.rows V)}

theorem low (p : Reserved S F W₀ c (P.atQ 0).δ B A K R) (lo : Below S F W₀ c)
    (left : ∀ x y, π₀ (name x y) = x) (lock : Locked S name K (slope S)) :
    Price π₀ name F (d.branch V (levels S.n)) := by
  refine d.grid.split (q:=trials V P) p (lowCap S W₀ B) (.inl rfl) ?_
  intro G sub r _ b h
  have l := lo.take sub r
  rcases h with z|z
  · exact (d.below b l z (need V P).1 (need V P).2 left lock).grow (Nat.le_add_right _ _)
  have e : Escape S G (pass W₀ r) c := by
    intro x y g t u lt
    obtain ⟨_,_,w,s,m⟩ := z g lt
    exact w.escape (b.pair_lo l g g lt) b.bound.long s m
  exact (Price.sparse (escapes V P (levels S.n) b.bound.pc b.bound.cap
    d.up.one d.enough b.toRun e) S.rank_size).grow (Nat.le_add_left _ _)

theorem high (p : Reserved S F W₀ c (P.atQ 0).δ B A K R) (hi : Above S F W₀ c)
    (left : ∀ x y, π₀ (name x y) = x) (lock : Locked S name K (volume S)) :
    Price π₀ name F (d.branch V (levels S.n)) := by
  refine d.grid.split (q:=trials V P) p (highCap S B) (.inr rfl) ?_
  intro G sub r _ b h
  have l := hi.take sub r
  rcases h with z|z
  · exact (d.above b l z (need V P).1 (need V P).2 left lock).grow (Nat.le_add_right _ _)
  apply Price.empty
  intro x y g
  have count := (need V P).1
  let t : Fin (trials V P) := ⟨0,by omega⟩
  let u : Fin (trials V P) := ⟨1,by omega⟩
  have lt : t < u := Nat.zero_lt_one
  obtain ⟨_,_,w,s,m⟩ := z g lt
  exact w.impossible (b.pair_hi l g lt) b.bound.long (b.small g g t).1 s m

end Tests

end
end Voronoi.Chords
