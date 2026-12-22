import Voronoi.Stations.Rows

/-!
# Applying the affine comparison to remote second contacts
-/

namespace Voronoi.Stations

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z z' x' y' : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {a t h w p g : Finset S.label → ℝ}
variable {f : ℕ → ℕ} {root : Finset S.label → Finset S.label}
open Breadth Paths
variable {tag : Keys S n} {axis : Fin n → R3}
variable {b : Frame R3} {B₁ B₂ : Site R3} {D₀ : R3} {α β γ : ℝ}
variable {side : S.label → Prop} {A₀ : Fin n → S.label → S.label → Finset S.label}
variable {G : S.label → S.label → Prop}
variable {u₀ v₀ : Bool} {B : Data S.label}

theorem long_station (p₀ : Pin S ε s D i x y x) (t₀ : 1000*s ≤ H) (size : H < ‖S.Q i y‖) :
    Far S s i x y ∧ H < 2*|pos S i y| := by
  have n₀ := p₀.off _ (.inr rfl)
  have f₀ := foot_le (S:=S) i y
  have u := norm_nonneg (S.Q i x)
  exact ⟨⟨p₀.hit,p₀.near,n₀,by linarith only [f₀,t₀,size,n₀,p₀.near,u],
    by linarith only [f₀,t₀,size,n₀,p₀.near,u]⟩,
    by linarith only [f₀,t₀,size,n₀,p₀.near,u]⟩

theorem Far.short (m : Far S s i x y) : |pos S i y| ≤ 2*S.d i := by
  have p := Aspect.span m.hit.mem m.hit.left m.hit.right
  linarith only [p,m.near,m.long,m.away,station_le (S:=S) i y,
    norm_le_norm_sub_add (S.Q i y) (S.Q i x)]

theorem ordered (L R : Set ℝ)
    (gap : ∀ T ∈ L, ∀ T' ∈ R, 10*|T| < |T'|)
    (sign : ∀ T ∈ R, decide (0 ≤ T) = u₀) : Ordered L R := by
  refine ⟨?_,gap⟩
  cases u₀
  · right
    intro T' l T h
    have d := gap T h T' l
    rw [abs_of_neg (lt_of_not_ge (of_decide_eq_false (sign _ l)))] at d
    linarith only [d,neg_le_abs T,abs_nonneg T]
  left
  intro T h T' l
  have d := gap T h T' l
  rw [abs_of_nonneg (of_decide_eq_true (sign _ l))] at d
  linarith only [d,le_abs_self T,abs_nonneg T]

theorem Rows.remote {A₀ : Fin (n*9+1) → S.label → S.label → Finset S.label}
    (d₀ : Rows S B ε J s F A₀ u₀ v₀) (p₀ : Board S c ε η J B)
    (test : AngleTest (χ:=χ) c n f)
    (all : ∀ r ⦃x y⦄, F x y → Far S s (A₀ r x y) x y)
    (gap : ∀ ⦃r r'⦄, r < r' → ∀ ⦃x y z v⦄, F x y → F z v →
      10*|pos S (A₀ r x y) y| < |pos S (A₀ r' z v) v|)
    (sign : ∀ r, ∃ e, ∀ ⦃x y⦄, F x y → decide (0 ≤ pos S (A₀ r x y) y) = e)
    (q : ℕ) : Sparse univ F q (charge n f (levels S.n)) := by
  let L := fun r => {T | ∃ x y, F x y ∧ T = pos S (A₀ r x y) y}
  have o ⦃r r'⦄ (e : r < r') : Ordered (L r) (L r') := by
    obtain ⟨l,h⟩ := sign r'
    refine ordered (u₀:=l) _ _ ?_ ?_
    · rintro _ ⟨x,y,a,rfl⟩ _ ⟨z,v,u,rfl⟩
      exact gap e a u
    rintro _ ⟨x,y,a,rfl⟩
    exact h a
  let b := Angular.axes B.frame u₀
  have a ⦃r r'⦄ (lt : r < r') ⦃x y z⦄ (h : F x y) (l : F x z) :
      Advance S b (A₀ r x y) x y (A₀ r' x z) := by
    have m := d₀.left lt h l
    have g := (m.turn p₀).move m.mem
    refine ⟨g.turn,?_⟩
    unfold b
    linarith only [g.margin,(all r h).short,p₀.thin _ m.mem,S.positive_d _ m.mem]
  let d : Series S b s F (n*9+1) := ⟨A₀,L,o,all,fun _ x y h => ⟨x,y,h,rfl⟩,@a⟩
  exact d.angular (axes_caps p₀.caps u₀) (d₀.angular p₀) test q

end
end Voronoi.Stations
