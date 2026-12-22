import Voronoi.Pin.Order

/-!
# Counting the classes with and without a short chord
-/

namespace Voronoi.Pin

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse Bundle
open scoped Classical
noncomputable section

variable {S : Sample R3} {i j k l : Finset S.label} {x y u v : S.label}
variable {N O X Y U V : R3} {a d m r s c θ τ ε δ σ A B C H T K M R ρ κ : ℝ}
variable {n q b D k₀ : ℕ} {P : Angles}
variable {f : ℕ → ℕ} {F : Finset (Finset S.label)}
variable {z : Finset S.label → R3} {g : Finset S.label → Finset S.label}
variable {L : Finset ((R3 × R3) × ℝ)} {𝒢 : Anchors.Grid L} {w : (R3 × R3) × ℝ → ℕ}
variable {E : Finset (S.label × S.label)}

def Marked (S : Sample R3) (N : R3) (θ ρ : ℝ) (i : Finset S.label) :=
  ∃ x ∈ i, Close S N θ ρ i x

theorem protected_count (V : Motion) (P : Angles) (p : Settings τ ρ c) :
    Guard.Bound (χ:=none) (fun S => ∃ θ N, Cone τ θ N S ∧ 402*θ ≤ (P.atQ 0).δ*c ∧
      Guard.Cap S ∧ ∀ i ∈ S.M, Marked S N θ ρ i) := by
  obtain ⟨m,high⟩ := pow_unbounded_of_one_lt 8 (by norm_num : (1:ℝ) < 2)
  refine (grids V P p).partition (m+1) ?_
  rintro S ⟨θ,N,a,sm,cap,t⟩
  haveI : Nonempty S.label := Fintype.card_pos_iff.mp S.positive
  choose! x h e using (show ∀ i ∈ S.M, ∃ x ∈ i, Close S N θ ρ i x from t)
  let f := Dyadic.color m ∘ S.r
  refine ⟨Fin (m+1),f,(card_le_univ _).trans (by simp),?_⟩
  intro i _
  have sub : (S.piece f i).M ⊆ S.M := fun _ h => (mem_fiber.mp h).1
  refine ⟨θ,N,fun j => S.Q j (x j),⟨a.sub sub,fun _ l _ u _ s _ v => cap _ (sub l) _ u _ (sub s) _ v,
    p.toSmall,fun j m => ⟨x j,h j (sub m),(e j (sub m)).sub sub m,rfl⟩,?_⟩,sm⟩
  intro j u l v r
  have d : f l = f j := (mem_fiber.mp v).2.trans (mem_fiber.mp u).2.symm
  exact le_of_not_gt (fun b => r.not_gt (Dyadic.gap high.le (S.positive_r _ (sub v))
    (S.positive_r _ (sub u)) d b))

theorem open_count (V : Motion) (P : Angles) (p : Settings τ ρ c) :
    Guard.Bound (χ:=none) (fun S => ∃ θ N, Cone τ θ N S ∧ 402*θ ≤ (P.atQ 0).δ*c ∧
      ∀ i ∈ S.M, ¬Marked S N θ ρ i) := by
  obtain ⟨R,n,f,s,_,_,t⟩ := diameter_test V P p
  apply Guard.Bound.of_feasible
  refine by_width (R3 × R3) V (n:=n) (R:=R) (Width.band_count V P) s ?_
  rintro q S ⟨θ,N,a,sm,w⟩
  refine ⟨stretch N θ,S.d,a.gauge,?_,?_⟩
  · intro i _ x _ F m fit
    let O := S.Q i x
    let Y := (S.inUnits O one_pos).within F m
    have e : Y.d = S.d := funext fun _ => div_one _
    have b : Fits Y N θ := by
      intro j hj y hy
      rw [e]
      change dist (stretch N θ ((S.inUnits O one_pos).Q j y)) (stretch N θ 0) ≤ _
      rw [origin a.pt]
      exact fit _ hj _ hy
    have z : ∀ C : Series Y Y.d n R, Sparse univ C.record q (f (levels Y.n)) := by
      intro C
      refine t q Y N θ ((a.shift O).sub m) sm b C ?_
      intro t _ _ j hj _ _ y hy _
      obtain ⟨v,u,d⟩ := Close.back (S:=S) (O:=O) a.pt m hy
      exact False.elim (w j (m (C.sub t hj)) ⟨y,u.left,v,u,d⟩)
    rw [e] at z
    exact z
  intro _ _ _ _ F m b _
  exact represents (P:=fun T => OneBand T.M T.d) (S:=S.within F m) b

theorem both (V : Motion) (P : Angles) (p : Settings τ ρ c) :
    Guard.Bound (χ:=none) (fun S => ∃ θ N, Cone τ θ N S ∧ 402*θ ≤ (P.atQ 0).δ*c ∧ Guard.Cap S) := by
  refine (protected_count V P p).split (open_count V P p) ?_
  rintro S ⟨θ,N,w,sm,cap⟩
  let f := fun i => decide (Marked S N θ ρ i)
  refine ⟨f,?_⟩
  intro i _
  have sub : (S.piece f i).M ⊆ S.M := fun _ h => (mem_fiber.mp h).1
  have eq (j) (h : j ∈ (S.piece f i).M) : f j = f i := (mem_fiber.mp h).2
  by_cases z : f i = true
  · refine .inl ⟨θ,N,w.sub sub,sm,fun _ l _ u _ s _ v => cap _ (sub l) _ u _ (sub s) _ v,?_⟩
    intro j h
    obtain ⟨x,hx,c⟩ := (show Marked S N θ ρ j from of_decide_eq_true ((eq _ h).trans z))
    exact ⟨x,hx,c.sub sub h⟩
  refine .inr ⟨θ,N,w.sub sub,sm,?_⟩
  rintro j h ⟨x,hx,y,a,l⟩
  have m : Marked S N θ ρ j := ⟨x,hx,y,⟨sub h,a.left,a.right,a.ne⟩,l⟩
  exact z ((eq _ h).symm.trans (decide_eq_true m))

end
end Voronoi.Pin
