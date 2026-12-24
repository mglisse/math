import Voronoi.Tilted.Data

/-!
# A location recorded for each end of the short chord
-/

namespace Voronoi.Tilted

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {a t : Finset S.label → ℝ}
open Breadth Paths
open Precision
variable {b₀' : Finset S.label → ℕ} {r₀ s₀ : ℕ} {T₀ U₀ : Finset S.label}
open ShortPairs Powers
variable {b : Finset S.label → ℕ}

def End (S : Sample R3 χ) (i : Finset S.label) (x : S.label) :=
  ∃ y, S.Hit i x y ∧ ShortAt S i x y

structure Located (S : Sample R3 χ) (t : Finset S.label → ℝ)
    (O : R3) (ρ : ℝ) (i : Finset S.label) : Prop where
  mem : i ∈ S.M
  pos : 0 < ρ
  large : ρ ≤ 10^25*t i
  close : ∀ ⦃x⦄, End S i x → dist O (S.Q i x) ≤ 50*ρ

theorem ends (p : Data S a t) (e : S.Hit i x y) :
    End S i x ∨ End S i y := by
  obtain ⟨u,v,b,l⟩ := p.some_short e.mem
  by_cases h : x = u
  · subst x; exact .inl ⟨_,b,l⟩
  by_cases q : x = v
  · subst x; exact .inl ⟨_,b.symm,swap l⟩
  have eq : {x,u,v} = i := by
    refine eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨e.left,insert_subset_iff.mpr
      ⟨b.left,singleton_subset_iff.mpr b.right⟩⟩) ?_
    simp [p.size3 e.mem,h,q,b.ne]
  have z := e.right
  rw [← eq,mem_insert,mem_insert,mem_singleton] at z
  rcases z with rfl|rfl|rfl
  · exact False.elim (e.ne rfl)
  · exact .inr ⟨_,b,l⟩
  exact .inr ⟨_,b.symm,swap l⟩

namespace Located
variable (p : Data S a t) (l : Located S t O ρ i) (q : Located S t O ρ j)
include p l

theorem near (mx : x ∈ i) : dist O (S.Q i x) ≤ 50*ρ+S.d i := by
  obtain ⟨u,v,h,z⟩ := p.some_short l.mem
  exact (dist_triangle _ (S.Q i u) _).trans (add_le_add (l.close ⟨_,h,z⟩)
    ((S.s.mark _ l.mem).spread _ h.left _ mx))

include q

theorem distance (mx : x ∈ i) (hx : x ∈ j) :
    ‖S.Q i x-S.Q j x‖ ≤ 100*ρ+S.d i+S.d j := by
  rw [← dist_eq_norm]
  linarith only [l.near p mx,q.near p hx,dist_triangle_left (S.Q i x) (S.Q j x) O]

theorem sides (e : S.Hit i x y) (f : S.Hit j x y) :
    ‖side S i x y‖ ≤ 6*a j*(100*ρ+S.d i+S.d j)+a j*S.d j :=
  (Returns.station_projection p.toMeasurements f.symm i).trans
    (add_le_add (mul_le_mul_of_nonneg_left (l.distance p q e.right f.right)
      (mul_pos (by norm_num) (p.pa _ f.mem)).le) le_rfl)

theorem width_change (e : S.Hit i x y) (f : S.Hit j x y)
    (h : S.d i ≤ 2*length S i x y) :
    a i*S.d i ≤ 18*(6*a j*(100*ρ+S.d i+S.d j)+a j*S.d j) :=
  (p.thick e h).trans (mul_le_mul_of_nonneg_left
    (max_le (l.sides p q e f) (l.sides p q e.symm f.symm)) (by norm_num))

end Located

end
end Voronoi.Tilted
