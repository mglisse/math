import Voronoi.Powers.Weak

/-!
# Locating the only possible obstruction
-/

namespace Voronoi.Powers

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {a t : Finset S.label → ℝ}
open Breadth Paths
open Precision
variable {b₀' : Finset S.label → ℕ} {r₀ s₀ : ℕ} {T₀ U₀ : Finset S.label}
open ShortPairs

theorem weak_of_failure (f : S.Hit i x y)
    (l : 4*length S i x y < S.d i)
    (b : ¬(Visits.width S i i*length S i x y ≤ 4*width S i x y*S.d i ∧
      Soft.gap S x y*S.d i ≤ 4*width S i x y))
    (v : 4*Soft.gap S x y*S.d i < Visits.width S i i) :
    Weak S i x y := by
  have p := Visits.positive f.mem (Subset.refl _)
    (by rw [S.s.size _ f.mem]; omega)
  have w : 4*width S i x y < Visits.width S i i := by
    rcases not_and_or.mp b with h|h
    · apply lt_of_mul_lt_mul_right _ (S.positive_d _ f.mem).le
      linarith only [h,mul_le_mul_of_nonneg_left l.le p.le,
        mul_pos p (S.positive_d _ f.mem)]
    linarith only [v,h,p]
  unfold Weak
  rw [symmetry]
  unfold Soft.gap at v
  linarith only [w,v]

theorem obstruction (mi : i ∈ S.M) (bad : ¬Soft.Large S 4 i) :
    ∃ x y, S.Hit i x y ∧ ShortAt S i x y ∧ Weak S i x y := by
  unfold Soft.Large at bad
  push Not at bad
  obtain ⟨x,mx,y,my,ne,l,b,v⟩ := bad
  have f : S.Hit i x y := ⟨mi,mx,my,ne⟩
  refine ⟨x,y,f,by unfold ShortAt; linarith only [l,length_pos f],weak_of_failure f l ?_ v⟩
  exact fun e => (b e.1).not_ge e.2

theorem protect (mi : i ∈ S.M) (sz : i.card = 3) (bad : ¬Soft.Large S 4 i)
    (g : S.Hit i u v) (d : S.d i ≤ 2*length S i u v) :
    Visits.width S i i ≤ 18*width S i u v := by
  obtain ⟨x,y,f,l,w⟩ := obstruction mi bad
  by_contra! h
  rcases weak_unique sz f g w (weak_long g d h) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact (not_lt.mpr d) l
  exact (not_lt.mpr d) (swap l)

end
end Voronoi.Powers
