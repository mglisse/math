import Voronoi.Travel.Views

/-!
# Using the two tests on separated annuli of normal data
-/

namespace Voronoi.Travel

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v : S.label}
variable {N O Z X Y U V Q W : R3} {b d r c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {w : Finset S.label → ℝ}
variable {f : ℕ → ℕ}
variable {N₀ : ℕ}
variable {z z' : S.label}
open Breadth
variable {t a : Finset S.label → ℝ}
variable {m l₀' : ℕ}
variable {signs : Bool → Bool} {V₀ W₀ : R3} {B₀ : ℕ}
variable {p : Polar.Test R3 q χ} {g : Finset S.label → Finset S.label}
variable {z₀ : Finset S.label → R3} {b₁ : ℕ}
variable {r₁ : ℝ} {a₁ : Annuli b₁ K}

def observation (S : Sample R3 χ) (D : ℝ) (z : Finset S.label → R3)
    (g : Finset S.label → Finset S.label) (j : Finset S.label)
    (p : Polar.Test R3 q χ) (w : Annuli b₁ K) (tag : Bool) (t : Fin b₁) (x y : S.label) :=
  ∃ i, S.Hit i x y ∧ radius S D z g j i ∈ Set.Icc (w.lo t) (w.hi t) ∧
    decide (radius S D z g j i ≤ Width.cut p * scale S D i) = tag

namespace Scene
variable (s : Scene p S T D U z₀ g)
include s

theorem close_count (hj : j ∈ S.M) {w : Annuli b₁ K}
    (wide : 10000000000000000000*Width.cut p ≤ K)
    (pk : 0 < K) (z : Fin n → Fin b₁) (mono : StrictMono z) (test : Trial (χ:=χ) n f) :
    Sparse univ (fun x y => ∀ t, observation S D z₀ g j p w true (z t) x y) q (f (levels S.n)) := by
  let R := radius S D z₀ g j
  let A (t : Fin n) := S.M.filter fun i =>
    R i ∈ Set.Icc (w.lo (z t.rev)) (w.hi (z t.rev)) ∧ R i ≤ Width.cut p * scale S D i
  refine test q S (fun _ => T) U _ ⟨s.strides,s.cap,A,?_,?_⟩
  · intro a b l i mi k mk
    obtain ⟨hi,⟨li,_⟩,ci⟩ := mem_filter.mp mi
    obtain ⟨hk,⟨lk,uk⟩,ck⟩ := mem_filter.mp mk
    refine s.together hi hk ci ck (s.gap hi hk ((w.lo_pos _).trans_le lk) hj wide ci ?_)
    exact (mul_le_mul_of_nonneg_left uk pk.le).trans
      ((w.gaps (mono (Fin.rev_lt_rev.mpr l))).trans li)
  intro x y g t
  obtain ⟨i,u,v,r⟩ := g t.rev
  exact ⟨i,mem_filter.mpr ⟨u.mem,v,of_decide_eq_true r⟩,u⟩

theorem far_count (hj : j ∈ S.M) {w : Annuli b₁ K} (large : 32*p.K ≤ K)
    (f : Fin p.b → Fin b₁) (mono : StrictMono f)
    (prior : ∀ t, 100*scale S D j ≤ w.lo (f t)) (check : p.Controls S N₀) :
    Sparse univ (fun x y => ∀ t, observation S D z₀ g j p w false (f t) x y) q N₀ := by
  have gaps {t u : Fin p.b} (lt : t < u) : p.K*(4*w.hi (f t)) ≤ w.lo (f u)/8 := by
    have e := (w.lo_pos (f t)).trans_le (w.valid _)
    linarith only [mul_le_mul_of_nonneg_right large e.le,w.gaps (mono lt)]
  have c := check _ (s.unit _ (s.grid.mem _ hj)) (fun t => w.lo (f t)/8)
    (fun t => 4*w.hi (f t)) (fun t => by linarith only [w.lo_pos (f t)])
    (fun t => by linarith only [w.lo_pos (f t),w.valid (f t)]) (fun _ _ lt => gaps lt)
  refine c.mono ?_
  intro x y h t
  obtain ⟨i,u,⟨a,b⟩,r⟩ := h t
  have m := (lt_of_not_ge (of_decide_eq_false r)).le
  have z (x) (hx : x ∈ i) := s.far u.mem hj (r₁:=radius S D z₀ g j i) rfl ((prior t).trans a) m hx
  obtain ⟨v,d⟩ := z x u.left
  have e := (div_le_div_of_nonneg_right a (by norm_num : (0:ℝ) ≤ 8)).trans v.lower
  refine ⟨i,⟨u,(half_pos (S.positive_r _ u.mem)).trans_le v.low,?_,v.upper.trans d,?_⟩,
    e,v.upper.trans (mul_le_mul_of_nonneg_left b (by norm_num))⟩
  · exact lt_of_lt_of_le (div_pos (w.lo_pos _) (by norm_num)) e
  · exact fun a ha => (z a (u.mem_of ha)).1.small

theorem tally (hj : j ∈ S.M) (w : Annuli b₁ K)
    (large : 32*p.K ≤ K) (wide : 10000000000000000000*Width.cut p ≤ K) (small : 40000 ≤ K)
    (ang : p.Controls S N₀) (test : Trial (χ:=χ) n f)
    (many : 2*(p.b+n) < b₁) :
    Sparse univ (w.record (occurrences S.M) (key S D z₀ g) j) q (2^b₁*(N₀+f (levels S.n))) := by
  let G := w.record (occurrences S.M) (key S D z₀ g) j
  by_cases used : ∃ x y, G x y
  case neg => exact Sparse.empty fun x y h => used ⟨x,y,h⟩
  have len : Fintype.card Bool * (p.b+n) < b₁ := by simpa using many
  have r : 2^b₁ = Fintype.card Bool ^ b₁ := by simp
  rw [r]
  refine Sparse.steps (observation S D z₀ g j p w) len ?_ ?_
  · intro x y g' t
    obtain ⟨i,u,v⟩ := g'.2 t
    exact ⟨_,i,Sample.hit u,v,rfl⟩
  intro tag t₀
  cases tag
  · let z := fun t : Fin p.b => Count.tail t₀ (Fin.castAdd n t)
    have mono : StrictMono z := fun _ _ e => (Count.tail t₀).strictMono (show
      Fin.castAdd n _ < Fin.castAdd n _ from e)
    have prior (t) : 100*scale S D j ≤ w.lo (z t) := by
      obtain ⟨x,y,g'⟩ := used
      obtain ⟨i,u,a,c⟩ := g'.2 (t₀ 0)
      have hi := (Sample.hit (S:=S) u).mem
      have z' := s.ratio hj hi (by rw [dist_comm]; exact (w.lo_pos _).trans_le a)
      rw [dist_comm] at z'
      have lt : t₀ 0 < z t := first_tail _ _
      have p := mul_le_mul_of_nonneg_right small ((w.lo_pos (t₀ 0)).trans_le (w.valid _)).le
      linarith only [w.gaps lt,z',c,p]
    refine ((s.far_count hj large z mono prior ang).grow (Nat.le_add_right _ (f (levels S.n)))).mono ?_
    exact fun _ _ h t => h.2 (Fin.castAdd n t).succ
  · let z := fun t : Fin n => Count.tail t₀ (Fin.natAdd p.b t)
    have mono : StrictMono z :=
      fun x y h => (Count.tail t₀).strictMono (by
        change p.b+x.val < p.b+y.val
        exact Nat.add_lt_add_left h _)
    refine ((s.close_count hj wide (by linarith only [small]) z mono test (w:=w)).grow
      (Nat.le_add_left _ N₀)).mono ?_
    exact fun _ _ h t => h.2 (Fin.natAdd p.b t).succ

end Scene

end
end Voronoi.Travel
