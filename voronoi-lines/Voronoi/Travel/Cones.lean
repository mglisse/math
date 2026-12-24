import Voronoi.Travel.Switch
import Voronoi.Agreement.Weak

/-!
# Synchronized scalar coordinates control ordinary distances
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

structure Cap (S : Sample R3 χ) (U : R3) : Prop where
  unit : ‖U‖ = 1
  near : ∀ i ∈ S.M, ∀ x ∈ i, 3 ≤ 4*inner ℝ U (S.L x).u

def view (p : Net m) (U : R3) : Option (Fin m) → R3
  | none => U
  | some k => U-(1/4:ℝ) • p.dir k

theorem Cap.test (h : Cap S U) (p : Net m) (k) : Test S (view p U k) := by
  cases k with
  | none =>
    refine ⟨h.unit.trans_le (by norm_num),fun i l x f => ?_⟩
    change 1 ≤ 2*inner ℝ U _
    linarith only [h.near _ l _ f]
  | some k =>
    rw [view]
    constructor
    · refine (norm_sub_le _ _).trans ?_
      rw [h.unit,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/4)]
      linarith only [p.bound k]
    intro i l x f
    have e := real_inner_le_norm (p.dir k) (S.L x).u
    rw [(S.L x).unit,mul_one] at e
    rw [inner_sub_left,real_inner_smul_left]
    linarith only [h.near _ l _ f,e,p.bound k]

structure Lead (U : R3) (b : Bool) (d : ℝ) (X Y : R3) : Prop where
  move : read U b X + 9000*d ≤ read U b Y
  dist : ‖Y-X‖ ≤ 8*(read U b Y-read U b X)

theorem lead (p : Net m) (d₀ : 0 < d)
    (h : ∀ k, read (view p U k) b₁ X + 9000*d ≤ read (view p U k) b₁ Y) :
    Lead U b₁ d X Y := by
  refine ⟨h none,?_⟩
  cases b₁
  · obtain ⟨k,g⟩ := p.sees (X-Y)
    rw [inner_sub_right,norm_sub_rev] at g
    have e := h (some k)
    simp only [view,read,orient,inner_sub_left,real_inner_smul_left,Bool.false_eq_true,if_false] at e ⊢
    linarith only [e,g,d₀]
  obtain ⟨k,g⟩ := p.sees (Y-X)
  rw [inner_sub_right] at g
  have e := h (some k)
  simp only [view,read,orient,inner_sub_left,real_inner_smul_left,if_true] at e ⊢
  linarith only [e,g,d₀]

structure Steps (S : Sample R3 χ) (F : S.label → S.label → Prop) (n : ℕ)
    (U : R3) (signs : Bool → Bool) where
  unit : ‖U‖ = 1
  row : Ribbon.Rows S F n
  hit : ∀ t e, S.Hit (row t e) e.val.1 e.val.2
  diam : Fin n → Edges F → ℝ
  pos : ∀ i e, 0 < diam i e
  range : ∀ i e a b, ‖spot S row i e a-spot S row i e b‖ ≤ diam i e
  ahead : ∀ ⦃i j⦄, i < j → ∀ e f a b, Lead U (signs b) (diam i e)
    (spot S row i e a) (spot S row j f b)

def keep (n : ℕ) := 2*n+2
def take (t : Fin n) : Fin (keep n) := ⟨2*t.val+1,by unfold keep; omega⟩

abbrev Tests (m : ℕ) := Bool × Option (Fin m)

theorem synchronize {j₀ : ℕ} (h : Cap S U) (p : Net m)
    {r₀ : Ribbon.Rows S F (keep (Agreement.need (j₀+1) n))} {size : Fin (keep (Agreement.need (j₀+1) n)) → Edges F → ℝ}
    (g : SetUp S signs F r₀ size)
    (sparse : ∀ G, Steps S G n U signs → Sparse univ G q N₀) :
    Sparse univ F q (Agreement.fees (Fintype.card (Tests m)) (j₀+1) n (levels S.n) * N₀) := by
  let R := fun t => r₀ (take t)
  let a := fun k : Tests m => fun t e => read (view p U k.2) (signs k.1) (spot S R t e k.1)
  let b := fun k t e => a k t e + 10000*size (take t) e
  refine Agreement.weak (r:=j₀+1) (b:=n) (card_univ.symm.trans_le S.rank_size) a b ?_ ?_ ?_
  · intro k t e
    exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (g.pos _ _).le)
  · intro k t u lt x e f v z
    let j : Fin (keep (Agreement.need (j₀+1) n)) := ⟨2*t.val+2,by unfold keep; omega⟩
    exact g.local_order (h.test p k.2) (a:=⟨0,by unfold keep; omega⟩) (b:=take t) (c:=j) (d:=take u)
      (show 0 < 2*t.val+1 from by omega) (by simp [take,j]) (by simp [take,j]; omega) v z k.1
  intro D good
  let G := fun x y => ∃ a : F x y, D ⟨(x,y),a⟩
  let E (e : Edges G) : Edges F := ⟨e.val,e.property.choose⟩
  let r := fun t (e : Edges G) => R (Agreement.kept (j₀+1) t) (E e)
  let d := fun t (e : Edges G) => size (take (Agreement.kept (j₀+1) t)) (E e)
  refine sparse G ⟨h.unit,r,fun _ _ => g.hit _ _,d,fun _ _ => g.pos _ _,
    fun _ _ _ _ => g.range _ _ _ _,?_⟩
  intro i j lt e f x y
  have pd : 0 < d i e := g.pos _ _
  refine lead p pd ?_
  intro k
  have l := good (y,k) lt e.property.choose_spec f.property.choose_spec
  change read (view p U k) (signs y) (spot S r i e y) + 10000*d i e ≤
    read (view p U k) (signs y) (spot S r j f y) at l
  have t : read (view p U k) (signs y) (spot S r i e x) ≤
      read (view p U k) (signs y) (spot S r i e y)+2*d i e :=
    read_near (g.range _ (E e) x y) (h.test p k) _
  linarith only [l,t,pd]

end
end Voronoi.Travel
