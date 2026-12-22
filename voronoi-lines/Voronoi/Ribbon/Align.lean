import Voronoi.Ribbon.Thick
import Voronoi.Pin.Estimate

/-!
# Reading the transverse spread directly from the lines
-/

namespace Voronoi.Ribbon

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse Bundle
open scoped Classical
noncomputable section

variable {S : Sample R3} {i j k l : Finset S.label} {x y u v : S.label}
variable {N O Z T X Y U V : R3} {a b d m r s c θ τ ε δ σ h A B C D E H K M R ρ κ : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {z : Finset S.label → R3} {g : Finset S.label → Finset S.label}
variable {f : ℕ → ℕ} {w : Finset S.label → ℝ}

variable {price : S.label → S.label → ℝ}

structure Profile {α : Type} (price : α → α → ℝ) (L : α → Site R3) (τ : ℝ) (i : Finset α)
    (X : R3) (s d W : ℝ) : Prop where
  pos : 0 < s
  angle : ∀ x ∈ i, ∀ y ∈ i, x ≠ y → gap (L x).u (L y).u ∈ Set.Icc (τ*s) s
  upper : ∀ x ∈ i, ∀ y ∈ i, x ≠ y → ‖(L x).residual ((L y).foot X)‖/s ≤ W
  longest : ∃ x ∈ i, ∃ y ∈ i, x ≠ y ∧ τ*W ≤ max d (‖(L x).residual ((L y).foot X)‖/s)
  lower : ∀ x ∈ i, ∀ y ∈ i, x ≠ y →
    τ*W ≤ max d (‖(L x).residual ((L y).foot X)‖/s) ∨
    (τ*W ≤ price x y ∧ τ*price x y ≤ W)

def tag (τ : ℝ) : FamilyTag τ where
  test r L i X s d := ∃ W, Profile r L τ i X s d W
  pos := by rintro α r L i X s d ⟨_,p⟩; exact p.pos
  angle := by rintro α r L i X s d ⟨_,p⟩; exact p.angle

def Good (τ : ℝ) (S : Sample R3) := (tag τ).Good S

theorem thin (p : Profile price S.L τ i (S.X i) s (S.d i) B)
    (lo : 0 < c) (tiny : c ≤ τ) (range : c*B ≤ S.d i) :
    Pin.Slender S.L c i (S.X i) s (S.d i) := by
  refine ⟨p.pos,fun x a y b d => ⟨(mul_le_mul_of_nonneg_right tiny p.pos.le).trans
    (p.angle _ a _ b d).1,(p.angle _ a _ b d).2⟩,?_⟩
  intro x a y b d
  have t := (div_le_iff₀ p.pos).mp (p.upper x a y b d)
  linarith only [mul_le_mul_of_nonneg_left t lo.le,mul_le_mul_of_nonneg_left range p.pos.le]

def farTag (τ c M : ℝ) : FamilyTag τ where
  test r L i X s d := ∃ W, Profile r L τ i X s d W ∧ 1000000*M*d < c*W
  pos := by rintro α r L i X s d ⟨_,p,_⟩; exact p.pos
  angle := by rintro α r L i X s d ⟨_,p,_⟩; exact p.angle

theorem oriented (pc : 0 < c) (cap : c ≤ 1) (t : 10000*c ≤ τ) (pp : c ≤ τ*τ)
    (big : 1 ≤ M) (p : (farTag τ c M).InPatch κ S) :
    ∃ N θ w, Wide (orient S N) N c θ w ∧ θ ≤ 8*κ ∧
      ∀ i ∈ S.M, 100*M*S.d i ≤ w i := by
  obtain ⟨r,a,pa,cap₀,N,n,h⟩ := p
  choose! s band W rel big₀ using fun i m => (h i m).2
  have near (i) (m : i ∈ S.M) (x) (l : x ∈ i) : gap (S.L x).u N ≤ 8*a/2 := by
    linarith only [(h i m).1 x l]
  have z (i) (m : i ∈ S.M) (x) (l : x ∈ i) (y) :=
    comparison (S.L x) (S.L y) (S.X i) (rel i m).pos (by linarith only [(band i m).2,pa] : s i ≤ 8*a)
      (by linarith only [(band i m).1]) n (near i m x l)
  have hi (i) (m : i ∈ S.M) : 1000000*S.d i < c*W i := by
    linarith only [big₀ i m,mul_le_mul_of_nonneg_right big (S.positive_d i m).le]
  have pos (i) (m : i ∈ S.M) : 0 < W i :=
    pos_of_mul_pos_right (by linarith only [S.positive_d _ m,hi i m] : 0 < c*W i) pc.le
  let R (i x y) := dist (stretch N (8*a) (S.Q i x)) (stretch N (8*a) (S.Q i y))
  have small {i x y} (e : S.Hit i x y) (l : R i x y < 100*c*(2*W i)) :
      max (S.d i) (‖(S.L x).residual (S.Q i y)‖/s i) < τ*W i := by
    have m := e.mem
    have l₀ := (z i m x e.left y).2
    change max _ _ ≤ _ at l₀
    apply max_lt
    · linarith only [hi _ m,S.positive_d i m,mul_le_mul_of_nonneg_right t (pos _ m).le]
    have b := le_trans (le_max_right _ _) l₀
    change ‖(S.L x).residual (S.Q i y)‖/s i ≤ 12*R i x y at b
    linarith only [b,l,mul_le_mul_of_nonneg_right t (pos i m).le,mul_pos pc (pos i m)]
  refine ⟨N,8*a,fun i => 2 * W i,⟨by positivity,n,pc,cap,?_,?_,?_,?_,?_⟩,
    by linarith only [cap₀],?_⟩
  · intro i m x l
    exact (face_gap (S.L x) n).le.trans (near i m x l)
  · intro i m
    change 1000000*S.d i ≤ c*(2*W i)
    linarith only [hi i m,S.positive_d _ m]
  · intro i m
    obtain ⟨x,hx,y,hy,d,b⟩ := (rel i m).longest
    refine ⟨x,y,⟨m,hx,hy,d⟩,?_⟩
    rw [orient_Q,orient_Q]
    exact le_of_not_gt fun g => b.not_gt (small (i:=i) (x:=x) (y:=y) ⟨m,hx,hy,d⟩ g)
  · intro i j x y e f l k
    rw [orient_Q,orient_Q] at l k
    have a₀ := ((rel i e.mem).lower _ e.left _ e.right e.ne).resolve_left
      (small (i:=i) (x:=x) (y:=y) ⟨e.mem,e.left,e.right,e.ne⟩ l).not_ge
    have b₀ := ((rel j f.mem).lower _ f.left _ f.right f.ne).resolve_left
      (small (i:=j) (x:=x) (y:=y) ⟨f.mem,f.left,f.right,f.ne⟩ k).not_ge
    change c*(2*W i) ≤ 2*W j
    linarith only [b₀.2,mul_le_mul_of_nonneg_right pp (pos i e.mem).le,
      mul_le_mul_of_nonneg_left a₀.1 (by linarith only [t,pc] : 0 ≤ τ)]
  · intro i m x l y r
    rw [orient_Q,orient_Q]
    by_cases ne : x = y
    · subst y
      rw [dist_self]
      exact mul_nonneg (by norm_num) (pos _ m).le
    have a₀ : dist (S.Q i x) (S.Q i y) ≤ S.d i := (S.s.mark _ m).spread _ l _ r
    have b : width (S.L x) (S.L y) (S.X i) (s i) ≤ W i := max_le
      (by change dist (S.Q i x) (S.Q i y) ≤ _
          linarith only [a₀,hi _ m,mul_le_mul_of_nonneg_right cap (pos i m).le,S.positive_d _ m])
      ((rel _ m).upper _ l _ r ne)
    exact (z i m x l y).1.trans (mul_le_mul_of_nonneg_left b (by norm_num))
  intro i m
  have pm : 0 < M := by linarith only [big]
  linarith only [big₀ i m,mul_le_mul_of_nonneg_right cap (pos i m).le,
    mul_pos pm (S.positive_d i m)]

end
end Voronoi.Ribbon

