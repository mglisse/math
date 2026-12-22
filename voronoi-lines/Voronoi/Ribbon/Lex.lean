import Voronoi.Ribbon.Plan

/-!
# Concatenating two orders of groups
-/

namespace Voronoi.Ribbon

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse Bundle
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v : S.label}
variable {N O Z T X Y U V : R3} {a b c d D m K L M R : ℕ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {z : Finset S.label → R3} {g : Finset S.label → Finset S.label}
variable {f : ℕ → ℕ} {r : Finset S.label → ℕ} {w : ℕ → Finset S.label → ℕ}

open Timeline

theorem earlier_group (p : i ∈ S.M) (t : j ∈ S.M)
    (lt : together S.M r w i < together S.M r w j) :
    r i ≤ r j ∧ (r i = r j → w (r i) i < w (r j) j) := by
  have e : code r w i < code r w j :=
    ((index_strict (S.M.image (code r w))).lt_iff_lt (mem_image_of_mem _ p)
      (mem_image_of_mem _ t)).mp lt
  rcases Prod.Lex.toLex_lt_toLex.mp e with l|⟨a,b⟩
  · exact ⟨le_of_lt l,fun d => False.elim ((ne_of_lt l) d)⟩
  exact ⟨le_of_eq a,fun _ => b⟩

/-- Keep the first row in each block. If the outer indices ever
overlap, every observation in the intervening rows belongs to one
outer group. -/
theorem alternative {E : Finset (S.label × S.label)}
    (z : Many E (contract (together S.M r w) (occurrences S.M)) (m*(n+1)+1)) :
    Many E (contract r (occurrences S.M)) m ∨
    ∃ l ∈ S.M.image r, Many E (contract (w l) (occurrences (piece S.M r l))) n := by
  obtain ⟨v,a,b⟩ := z
  choose i mi xi using fun t e => mem_image.mp (a t e)
  have inside (t) (e : E) : i t e ∈ S.M := (mem_occurrences.mp (mi t e)).1
  have order (t u) (l : t < u) (e f) := earlier_group (S:=S) (r:=r) (w:=w) (inside t e)
    (inside u f) ((xi _ _).trans_lt ((b _ _ l e f).trans_eq (xi _ _).symm))
  let step := index m n
  by_cases ok : ∀ t u, t < u → ∀ e f, r (i (step t 0) e) < r (i (step u 0) f)
  · exact .inl ⟨fun t e => r (i (step t 0) e),
      fun t e => mem_image_of_mem _ (mi _ _),ok⟩
  push Not at ok
  obtain ⟨t,u,l,e,f,h⟩ := ok
  let k := r (i (step t 0) e)
  let row := fun a : Fin n => step t a.succ
  have eq (s : Fin n) (g : E) : r (i (row s) g) = k := by
    refine le_antisymm ?_ (order _ _ (same t (Fin.succ_pos s)) e g).1
    exact (order _ _ (later l s.succ 0) g f).1.trans h
  right
  refine ⟨k,mem_image_of_mem _ (inside (step t 0) e),fun t e => w k (i (row t) e),?_,?_⟩
  · intro t e
    apply mem_image_of_mem
    have g := mem_occurrences.mp (mi (row t) e)
    exact mem_occurrences.mpr ⟨mem_filter.mpr ⟨g.1,eq t e⟩,g.2⟩
  intro x y g a b
  have d := (order (row x) (row y) (same t (Fin.succ_lt_succ_iff.mpr g)) a b).2
    ((eq x a).trans (eq y b).symm)
  rwa [eq x a,eq y b] at d

theorem concat
    (outer : Limit univ (contract r (occurrences S.M)) m D)
    (inner : ∀ l ∈ S.M.image r,
      Limit univ (contract (w l) (occurrences (piece S.M r l))) n d) :
    Limit univ (contract (together S.M r w) (occurrences S.M)) (m*(n+1)+1) (D+d) := by
  intro E sub u
  rcases alternative (S:=S) (r:=r) (w:=w) (m:=m) (n:=n) u with many|⟨k,hk,many⟩
  · exact fun p => (outer E sub many p).trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
  exact fun p => (inner k hk E sub many p).trans (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))

end
end Voronoi.Ribbon
