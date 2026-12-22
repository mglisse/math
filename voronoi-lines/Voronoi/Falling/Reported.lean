import Voronoi.Falling.Budget

/-!
# Giving a borrower the diameter of an earlier group
-/

namespace Voronoi.Falling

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

/-- A largest diameter among all marks in earlier groups, including
those discarded by the selection. -/
theorem previous (S : Sample R3 χ) (g : Finset S.label → ℝ) :
    ∃ r : Finset S.label → Finset S.label,
      ∀ i j, j ∈ S.M → g j < g i →
        r i ∈ S.M ∧ g (r i) < g i ∧ S.d j ≤ S.d (r i) := by
  let A := fun i => S.M.filter fun j => g j < g i
  choose! r m v using fun i (b : (A i).Nonempty) => exists_max_image _ S.d b
  refine ⟨r,?_⟩
  intro i j mj e
  have a : j ∈ A i := mem_filter.mpr ⟨mj,e⟩
  have d : (A i).Nonempty := ⟨j,a⟩
  exact ⟨(mem_filter.mp (m _ d)).1,(mem_filter.mp (m _ d)).2,v _ d _ a⟩

variable {F₀ : Finset (Finset S.label)} {r₀ : Finset S.label → Finset S.label}

namespace Kept
variable (b : Kept S c ε η J δ a t h g I root n)
include b

theorem borrowers (l : F₀ ⊆ I) (other : ∀ i ∈ F₀, i ≠ root i) :
    Borrowers c ε η J (S.within F₀ (l.trans b.inside)) := by
  obtain ⟨r,prev⟩ := previous S g
  let z := r ∘ root
  let w := fun i => enlargement η*S.d (z i)
  let p := fun i => S.d (root i)/1000
  have u := l.trans b.inside
  have first (i) (m : i ∈ F₀) := b.smaller (l m) (other _ m)
  have pick (i) (m : i ∈ F₀) : z i ∈ S.M ∧ g (z i) < g (root i) ∧ S.d i ≤ S.d (z i) :=
    prev _ _ (u m) (first _ m)
  have val (i) (m : i ∈ F₀) := b.mem (l m)
  have big (i) (m : i ∈ F₀) : S.d i ≤ w i :=
    (pick _ m).2.2.trans (le_mul_of_one_le_left (S.positive_d _ (pick _ m).1).le (large b.setup))
  have small (i) (m : i ∈ F₀) : 100000000*w i ≤ η*S.d (root i) := by
    unfold w
    rw [← mul_assoc]
    exact (b.enlarged (pick _ m).1 (val _ m) (pick _ m).2.1).trans
      (mul_le_mul_of_nonneg_right b.low (S.positive_d _ (val _ m)).le)
  have fine (i) (m : i ∈ F₀) : 32000*w i ≤ p i := by
    unfold p
    linarith only [small i m,mul_le_mul_of_nonneg_right b.setup.hc (S.positive_d _ (val _ m)).le,
      big i m,S.positive_d _ (u m)]
  have ord (i) (mi : i ∈ F₀) (j) (mj : j ∈ F₀) (e : 2*w i ≤ w j) :
      g (root i) < g (root j) := by
    by_contra! deny
    have d := (prev _ _ (pick _ mj).1 ((pick _ mj).2.1.trans_le deny)).2.2
    have p : w j ≤ w i := mul_le_mul_of_nonneg_left d (zero_le_one.trans (large b.setup))
    linarith only [p,e,big _ mi,S.positive_d _ (u mi)]
  have rows := b.toRows.sub u
  refine ⟨h,w,p,⟨b.setup,rows.dir,rows.cap,rows.bands,?_,fine,big⟩,?_,rows.pos,
    fun _ mi _ hu _ hx => rows.high mi hu hx,fun _ mi => rows.low mi,
    fun _ mi => rows.width_le mi,?_,rows.order,?_,?_,?_,?_⟩
  · intro i mi
    exact div_pos (S.positive_d _ (val i mi)) (by norm_num)
  · intro i mi
    exact b.much_smaller (pick _ mi).1 (pick _ mi).2.2
  · intro i mi
    exact b.budget (u mi) (pick _ mi).1 (val _ mi) (first _ mi) (pick _ mi).2.1
  · intro i mi j mj e
    linarith only [rows.gap _ mi _ mj e,(rows.width _ mj).1,
      mul_le_mul_of_nonneg_right (b.setup.ec.trans b.setup.cap) (rows.pos _ mi).le,
      rows.pos _ mj]
  · intro i mi j mj e
    exact b.jump_d (val _ mi) (val _ mj) (ord _ mi _ mj e)
  · intro i mi j mj e band x hx hy
    have g := b.apart (S:=S) (l mi) (l mj) (ord _ mi _ mj e) band hx hy
    have d := S.positive_d _ (val _ mi)
    have f := fine _ mi
    unfold p at f
    refine g.imp (fun q => (mul_le_mul_of_nonneg_left ?_ b.setup.jp.le).trans q)
      (fun q => (mul_le_mul_of_nonneg_left ?_ b.setup.jp.le).trans q)
    · linarith only [d,f]
    change S.d (root i)/1000 ≤ _
    linarith only [d,b.toRows.strong (val _ mi)]
  intro i mi x hx j mj y hy near gap
  refine b.turn (S:=S) (val _ mi) hx (u mj) hy (b.path _ (l mi)).2 b.cost ?_ gap
  exact near.trans (by linarith only [small _ mi,big _ mi,S.positive_d _ (u mi)])

end Kept

end
end Voronoi.Falling
