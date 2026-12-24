import Voronoi.Beacons.Blocked

/-!
# Converting an event in radius into one in chord length and position
-/

namespace Voronoi.Beacons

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
open Stations Midpoints
variable {f : Frame R3} {o : Bool} {P₀ : R3} {a₁ b₁ δ₁ : ℝ}
variable {o' : Bool}
open Rails Barriers

theorem End_close (p : End S a i x y D B f o o') (q : End S a j x v D B f o o')
    (d : 10*‖S.Q j x-S.Q i x‖ ≤ D) :
    ‖S.Q j x-S.Q i x‖ ≤ length S i x y + length S j x v := by
  have e := d
  rw [norm_sub_rev] at e
  obtain ⟨l,r₁⟩ := Nesting.bracket (p.pair q d) (q.pair p e) p.way q.way
  have u := length_pos p.hit
  have w := length_pos q.hit
  have a₀ := S.positive_r _ p.hit.mem
  have b₀ := S.positive_r _ q.hit.mem
  rw [Travel.length]
  cases o' <;> simp only [Travel.orient,Bool.false_eq_true,if_false,if_true] at l r₁ <;>
    apply abs_le.mpr <;> constructor <;> linarith only [l,r₁,p.error,q.error,u,w,
      mul_pos (div_pos b₀ a₀) u,mul_pos (div_pos a₀ b₀) w]

/-- At the lower end of the range the largest length in the band
will do. At the upper end we use the smallest length. -/
def Before (S : Sample R3 χ) (i j : Finset S.label) (x y v : S.label) :=
    2*S.r i ≤ S.r j ∨ length S i x y ≤ length S j x v

theorem le_length (p : End S a i x y D B f o o') (q : End S a j x v D B f o o')
    (d : 10*‖S.Q j x-S.Q i x‖ ≤ D) (h : Before S i j x y v) :
    length S i x y ≤ length S j x v := by
  rcases h with l|l
  · apply le_of_mul_le_mul_left _ (S.positive_r _ p.hit.mem)
    linarith only [p.rate q d l,mul_le_mul_of_nonneg_right l (length_pos p.hit).le]
  exact l

theorem event (p : End S a i x y D B f o o') (q : End S a j x v D B f o o')
    (w : End S a k x y D B f o o')
    (d : 10*‖S.Q j x-S.Q i x‖ ≤ D) (l : 10*‖S.Q j x-S.Q k x‖ ≤ D)
    (b : Before S i j x y v) (c : Before S j k x v y) :
    length S i x y ≤ length S j x v ∧ length S j x v ≤ length S k x y ∧
      ‖S.Q j x-S.Q i x‖ ≤ 2*length S j x v := by
  have h := le_length p q d b
  rw [norm_sub_rev] at l
  exact ⟨h,le_length q w l c,by linarith only [End_close p q d,h]⟩

variable {w : S.label}

structure Between (S : Sample R3 χ) (i j k : Finset S.label) (x y v : S.label) : Prop where
  low : length S i x y ≤ length S j x v
  high : length S j x v ≤ length S k x y
  near : ‖S.Q j x-S.Q i x‖ ≤ 2*length S j x v

theorem early (p : Entry S a t i x y z A f o o') (q : Entry S a t j x v z A f o o')
    (w₀ : Entry S a t k x y w B f o o') (g : B ≤ A) (d : Near S t i j x y v)
    (r₁ : Near S t i k x y y) (b : Before S i j x y v) (c : Before S j k x v y) :
    Between S i j k x y v := by
  have l := at_neighbor d p.toThin q.toThin le_rfl le_rfl
  have h := at_neighbor r₁ p.toThin w₀.toThin le_rfl g
  have m := p.close r₁
  have u := p.single.transfer (h.view w₀.toThin g p.pl) w₀.sign w₀.way m
  have e := event p.single.toEnd (q.mark l p.pl).toEnd u (p.close d)
    (h.move p.big p.pl l) b c
  exact ⟨e.1,e.2.1,e.2.2⟩

theorem late (p : Entry S a t k x y z A f o o') (q : Entry S a t j x v z A f o o')
    (w₀ : Entry S a t i x y w B f o o') (g : B ≤ A) (d : Near S t k j x y v)
    (r₁ : Near S t k i x y y) (b : Before S i j x y v) (c : Before S j k x v y) :
    Between S i j k x y v := by
  have l := at_neighbor d p.toThin q.toThin le_rfl le_rfl
  have h := at_neighbor r₁ p.toThin w₀.toThin le_rfl g
  have m := p.close r₁
  have u := p.single.transfer (h.view w₀.toThin g p.pl) w₀.sign w₀.way m
  have e := event u (q.mark l p.pl).toEnd p.single.toEnd
    (h.move p.big p.pl l) (p.close d) b c
  exact ⟨e.1,e.2.1,e.2.2⟩

end
end Voronoi.Beacons
