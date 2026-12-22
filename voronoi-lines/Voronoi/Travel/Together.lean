import Voronoi.Travel.Apart

/-!
# When both contacts move in the same direction
-/

namespace Voronoi.Travel

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v : S.label}
variable {N O Z X Y U V Q W : R3} {b d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {w : Finset S.label → ℝ}
variable {f : ℕ → ℕ}
variable {N₀ : ℕ}
variable {z z' : S.label}
open Breadth
variable {t a : Finset S.label → ℝ}
variable {m l₀' : ℕ}
variable {signs : Bool → Bool} {V₀ W₀ : R3} {B₀ : ℕ}
open Synchrony
variable {e e' : Edges F} {b₁ b₂ : Bool} {r₀ : Ribbon.Rows S F n}

namespace Steps

variable (p : Steps S F n U signs)

def coord (i : Fin n) (e : Edges F) (b : Bool) :=
  -read U (signs false) (p.loc i e b)

def positions (i : Fin n) : Finset ℝ :=
  univ.image fun z : Edges F × Bool => p.coord i z.1 z.2

theorem mem (i : Fin n) (e : Edges F) (b : Bool) : p.coord i e b ∈ p.positions i :=
  mem_image.mpr ⟨(e,b),mem_univ _,rfl⟩

theorem norm_le {i j : Fin n} (lt : i < j) (e f : Edges F) (a b : Bool)
    (same : signs true = signs false) :
    ‖p.loc j f b-p.loc i e a‖ ≤ 8*dist (p.coord j f b) (p.coord i e a) := by
  have h := (p.ahead lt e f a b).compare
  have eq : signs b = signs false := by cases b; rfl; exact same
  rw [eq] at h
  unfold coord
  rw [dist_neg_neg]
  exact h

theorem down (e₀ : Edges F) (same : signs true = signs false) : Down univ p.positions := by
  refine ⟨fun i _ => ⟨_,p.mem i e₀ false⟩,?_⟩
  intro i _ j _ lt x hx y hy
  obtain ⟨⟨e,a⟩,_,rfl⟩ := mem_image.mp hx
  obtain ⟨⟨f,b⟩,_,rfl⟩ := mem_image.mp hy
  have h := (p.ahead lt e f a b).move
  have eq : signs b = signs false := by cases b; rfl; exact same
  rw [eq] at h
  exact neg_lt_neg (lt_of_lt_of_le
    (lt_add_of_pos_right _ (mul_pos (by norm_num : (0:ℝ) < 9000) (p.pos i e))) h)

theorem separate (same : signs true = signs false) (e f : Edges F) (a b)
    {i j : Fin n} {o : ℝ} (core : dist (p.coord i e a) o ≤ R)
    (pr : 0 < R) (gap : 10000*R ≤ L)
    (out : ∀ x ∈ p.positions j, dist x o ∈ Set.Icc L H) :
    ‖p.loc j f b-p.loc i e a‖ ∈ Set.Icc (L/2) (16*H) := by
  have ne : i ≠ j := by
    rintro rfl
    linarith only [core,pr,gap,(out _ (p.mem _ e a)).1]
  obtain ⟨l,h⟩ := out _ (p.mem _ f b)
  have f₁ : dist (p.coord j f b) (p.coord i e a) ≤ ‖p.loc j f b-p.loc i e a‖ := by
    unfold coord
    rw [dist_neg_neg]
    exact projected p.unit _ _ _
  have f₂ : ‖p.loc j f b-p.loc i e a‖ ≤ 8*dist (p.coord j f b) (p.coord i e a) := by
    rcases lt_or_gt_of_ne ne with x|x
    · exact p.norm_le x _ _ _ _ same
    rw [norm_sub_rev,dist_comm]
    exact p.norm_le x _ _ _ _ same
  constructor
  · linarith only [pr,gap,core,l,f₁,dist_triangle (p.coord j f b) (p.coord i e a) o]
  linarith only [pr,gap,core,l,h,f₂,dist_triangle_right (p.coord j f b) (p.coord i e a) o]

include p in
theorem together (V : Motion χ) (q : ℕ) (e₀ : Edges F)
    (pack : Spatial.Packing ℝ 10000 N₀) (size : amount N₀ V.need ≤ n)
    (same : signs true = signs false) :
    Sparse univ F q (V.price V.need (levels S.n)) := by
  obtain ⟨o,_,d,_,_,⟨b,_,h⟩,out⟩ :=
    (p.down e₀ same).select (k:=V.need) (by norm_num : (0:ℝ) < 10000) pack
      (by rw [card_univ,Fintype.card_fin]; exact size)
  choose r _ t using out
  refine p.moving V q (p.loc b e₀ false) r (fun i => d.lo i/2) (fun i => 16*d.hi i)
    (fun i => (half_pos (d.lo_pos _)).le) ?_ ?_ ?_
  · intro i
    linarith only [d.lo_pos i,d.valid i]
  · intro i j lt
    linarith only [d.gaps lt,d.lo_pos i,d.valid i]
  exact fun i e z => p.separate same e₀ e false z (h _ (p.mem _ _ _)) d.core_pos (d.near i) (t i)

end Steps

theorem move (V : Motion χ) :
    ∃ n, ∀ q (S : Sample R3 χ) (F : S.label → S.label → Prop) U signs, Steps S F n U signs →
      Sparse univ F q (V.price V.need (levels S.n)) := by
  obtain ⟨N,pack⟩ := Spatial.packing ℝ 10000
  refine ⟨amount N V.need + V.need + 1,?_⟩
  intro q S F U signs p
  by_cases ne : ∃ x y, F x y
  case neg => exact Sparse.empty (fun x y f => ne ⟨x,y,f⟩)
  obtain ⟨x,y,a⟩ := ne
  let e : Edges F := ⟨(x,y),a⟩
  by_cases opp : signs true = signs false
  · exact p.together V q e pack (by omega) opp
  exact p.opposite opp V q e (by omega)

end
end Voronoi.Travel
