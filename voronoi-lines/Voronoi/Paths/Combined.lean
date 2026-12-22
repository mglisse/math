import Voronoi.Paths.Inner

/-!
# Counting all the retained marks
-/

namespace Voronoi.Paths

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
variable {tag : Keys S n} {axis : Fin n → R3}
variable {C₀ : Finset (Finset S.label × S.label)} {p₀ p₁ p₂ : Finset S.label × S.label}
variable {root : Finset S.label → Finset S.label}
variable {x' y' : S.label}

def Enlarged (K c ε η J : ℝ) (n : ℕ) (S : Sample R3 χ) :=
  ∃ a t w, ∃ tag : Keys S n, ∃ axis, Plan S K c ε η J a t w tag axis ∧
    ∀ i ∈ S.M, S.d i ≤ (η/100000)*w i

theorem enlarged (V : Motion χ) (p : Setup c ε η J) (s : Slow f) (d : Scales.Run (χ:=χ) c ε η J n m f)
    (g : Spacing K ε M) : Guard.Bound (χ:=χ) (Enlarged K c ε η J n) := by
  obtain ⟨l,cut⟩ := smaller_balls R3 (Scales.fine p)
  refine Ribbon.spatial_radius R3 V (a:=steps V m) (b:=m+1) (m:=l) (R:=M)
    (price_slow V s) s.density ?_
  rintro S ⟨a,t,w,tag,axis,h,short⟩
  refine ⟨id,w,h.tasks V d g _ (fun _ _ _ => trivial),?_⟩
  intro F sub Z band fit
  refine cut (S.within F sub) w id Z (ordinary _) (fun _ m => short _ (sub m)) band fit ?_
  intro I b O B _ u near
  exact ((h.sub sub).sub b).translated (O:=O) d (fun _ m => short _ (sub (b m))) u near

theorem planned (V : Motion χ) (P : Angles χ) (h : Setup c ε η J) (g : 100*c ≤ (P.atQ 0).δ)
    (K : ℝ) (n : ℕ) : Guard.Bound (χ:=χ) (Planned K c ε η J n) := by
  obtain ⟨m,f,s,d⟩ := Scales.run P h.pos g ε η J n
  obtain ⟨M,u⟩ := spacing K h.pe
  refine (kept V P s d u).split (enlarged V h s d u) ?_
  rintro S ⟨a,t,w,tag,axis,v⟩
  let r := fun i => decide (S.d i = w i)
  refine ⟨r,?_⟩
  intro i _
  have sub : (S.piece r i).M ⊆ S.M := fun _ h => (mem_fiber.mp h).1
  have eq (j) (m : j ∈ (S.piece r i).M) : r j = r i := (mem_fiber.mp m).2
  by_cases e : r i = true
  · exact .inl ⟨a,t,w,tag,axis,v.sub sub,fun _ l => of_decide_eq_true ((eq _ l).trans e)⟩
  exact .inr ⟨a,t,w,tag,axis,v.sub sub,fun j l => (v.kind _ (sub l)).resolve_left
    (fun z => e ((eq j l).symm.trans (decide_eq_true z)))⟩


def Separated (K c ε η J : ℝ) (S : Sample R3 χ) :=
  ∃ a t, Room S K c ε η J (unitCost η (levels S.n)) a t

theorem separated (V : Motion χ) (P : Angles χ) (h : Setup c ε η J) (g : 100*c ≤ (P.atQ 0).δ)
    (small : K*c ≤ 1) : Guard.Bound (χ:=χ) (Separated K c ε η J) := by
  obtain ⟨m,make⟩ := Assignment.plan h small
  obtain ⟨f,s,w⟩ := planned V P h g K m
  refine ⟨_,(Repetition.Small.const 2).mul s,?_⟩
  rintro S ⟨a,t,p⟩
  obtain ⟨I,root,b,x⟩ := assign S K η t h.ph
  have v := w _ (make S a t _ _ I root p x)
  have e : I.card ≤ (Count.support S.M).card * f (levels S.n) :=
    v.trans (Nat.mul_le_mul_right _ (card_le_card (support_mono x.sub)))
  exact b.trans ((Nat.mul_le_mul_left 2 e).trans_eq (by ring))

end
end Voronoi.Paths
