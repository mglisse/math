import Voronoi.Paths.Grow

/-!
# An order by the number of occupied diameter scales
-/

namespace Voronoi.Paths

open Finset
open scoped Classical
noncomputable section

variable {n m : ℕ}
variable {α : Type} {A : Finset α} {x y : α} {d w : α → ℝ} {K : ℝ} {r : α → ℕ}

/-- Rank half-open intervals [d i, w i) by the longest chain of
pairwise disjoint intervals ending there. -/
structure Intervals (A : Finset α) (d w : α → ℝ) (r : α → ℕ) : Prop where
  rise : ∀ i ∈ A, ∀ j ∈ A, w i ≤ d j → r i < r j
  prev : ∀ j ∈ A, 0 < r j → ∃ k ∈ A, w k ≤ d j ∧ r j = r k+1

theorem intervals (pd : ∀ i ∈ A, d i < w i) : ∃ r, Intervals A d w r := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    rcases A.eq_empty_or_nonempty with rfl|u
    · exact ⟨fun _ => 0,by constructor <;> simp⟩
    obtain ⟨x,hx,max⟩ := exists_max_image A d u
    obtain ⟨r,h⟩ := ih _ (erase_ssubset hx) (fun _ m => pd _ (mem_erase.mp m).2)
    let B := A.filter fun i => w i ≤ d x
    have ne (i) (mi : i ∈ A) (q : w i ≤ d x) : i ≠ x := by
      rintro rfl
      exact (pd _ mi).not_ge q
    let t := B.sup fun i => r i+1
    let s (i) := if i = x then t else r i
    have old {i} (m : i ∈ A.erase x) : s i = r i := if_neg (mem_erase.mp m).1
    refine ⟨s,?_,?_⟩
    · intro i mi j mj e
      have g := ne _ mi (e.trans (max _ mj))
      rw [old (mem_erase.mpr ⟨g,mi⟩)]
      by_cases a : j = x
      · subst j
        rw [show s x = t from if_pos rfl]
        exact le_sup (f:=fun i => r i+1) (mem_filter.mpr ⟨mi,e⟩ : i ∈ B)
      rw [old (mem_erase.mpr ⟨a,mj⟩)]
      exact h.rise _ (mem_erase.mpr ⟨g,mi⟩) _ (mem_erase.mpr ⟨a,mj⟩) e
    intro j mj p
    by_cases a : j = x
    · subst j
      rw [show s x = t from if_pos rfl] at p ⊢
      have b : B.Nonempty := by
        by_contra! deny
        simp [t,deny] at p
      obtain ⟨k,m,v⟩ := exists_max_image B (fun i => r i+1) b
      obtain ⟨l,f⟩ := mem_filter.mp m
      refine ⟨k,l,f,?_⟩
      rw [old (mem_erase.mpr ⟨ne _ l f,l⟩)]
      exact le_antisymm (Finset.sup_le v) (le_sup (f:=fun i => r i+1) m)
    have g : j ∈ A.erase x := mem_erase.mpr ⟨a,mj⟩
    rw [old g] at p ⊢
    obtain ⟨k,m,f,e⟩ := h.prev _ g p
    exact ⟨k,(mem_erase.mp m).2,f,by rw [old m,e]⟩

namespace Intervals
variable (h : Intervals A d w r)
include h

theorem grows (mx : x ∈ A) (my : y ∈ A) (l : r x < r y) : d x < d y := by
  obtain ⟨k,m,z,s⟩ := h.prev _ my (by omega)
  by_contra! e
  have t := h.rise _ m _ mx (z.trans e)
  omega

/-- Each lower rank has a member finishing before the given interval
starts. In particular the minimum right endpoints increase by rank. -/
theorem earlier (my : y ∈ A) {j : ℕ} (lt : j < r y) :
    ∃ k ∈ A, r k = j ∧ w k ≤ d y := by
  suffices ∀ m : ℕ, ∀ z ∈ A, r z = j+m+1 → ∃ k ∈ A, r k = j ∧ w k ≤ d z by
    exact this (r y-j-1) _ my (by omega)
  intro m
  induction m with
  | zero =>
    intro z mz v
    obtain ⟨k,b,a,s⟩ := h.prev _ mz (by omega)
    exact ⟨k,b,by omega,a⟩
  | succ m ih =>
    intro z mz v
    obtain ⟨k,b,_,s⟩ := h.prev _ mz (by omega)
    obtain ⟨i,u,l,e⟩ := ih k b (by omega)
    exact ⟨i,u,l,e.trans (h.grows b mz (by omega)).le⟩

end Intervals

structure Ranked (A : Finset α) (d : α → ℝ) (K : ℝ) (r : α → ℕ) : Prop where
  rise : ∀ i ∈ A, ∀ j ∈ A, K*d i ≤ d j → r i < r j
  prev : ∀ j ∈ A, 0 < r j → ∃ k ∈ A, K*d k ≤ d j ∧ r j = r k+1

theorem ranks (pk : 2 ≤ K) (pd : ∀ i ∈ A, 0 < d i) : ∃ r, Ranked A d K r := by
  have f (i) (mi : i ∈ A) : d i < K*d i := by
    linarith only [mul_le_mul_of_nonneg_right pk (pd _ mi).le,pd _ mi]
  obtain ⟨r,h⟩ := intervals (w:=fun i => K*d i) f
  exact ⟨r,h.rise,h.prev⟩

namespace Ranked
variable (h : Ranked A d K r)
include h

theorem grows (mx : x ∈ A) (my : y ∈ A) (l : r x < r y) : d x < d y :=
  (show Intervals A d (fun i => K*d i) r from ⟨h.rise,h.prev⟩).grows mx my l

theorem jump (mx : x ∈ A) (my : y ∈ A)
    (g : ∀ i ∈ A, ∀ j ∈ A, K*d i ≤ d j → 2*w i ≤ w j)
    (pk : 0 < K) (l : r x+m+1 < r y) :
    (2:ℝ)^(m+1)*w x ≤ w y := by
  induction m generalizing y with
  | zero =>
    rw [pow_one]
    obtain ⟨k,b,a,s⟩ := h.prev _ my (by omega)
    have f : r x < r k := by omega
    exact g _ mx _ my ((mul_le_mul_of_nonneg_left (h.grows mx b f).le pk.le).trans a)
  | succ m ih =>
    obtain ⟨k,b,a,s⟩ := h.prev _ my (by omega)
    rw [pow_succ',mul_assoc]
    exact (mul_le_mul_of_nonneg_left (ih b (by omega)) (by norm_num)).trans (g _ b _ my a)

theorem colored (mx : x ∈ A) (my : y ∈ A) (l : K*d x ≤ d y)
    (col : r x % (m+2) = r y % (m+2))
    (g : ∀ i ∈ A, ∀ j ∈ A, K*d i ≤ d j → 2*w i ≤ w j) (pk : 0 < K) :
    (2:ℝ)^(m+1)*w x ≤ w y := by
  refine h.jump mx my g pk ?_
  have z := h.rise _ mx _ my l
  have a := Nat.mod_add_div (r x) (m+2)
  have b := Nat.mod_add_div (r y) (m+2)
  have q : r x / (m+2) < r y / (m+2) := by
    by_contra! deny
    have := Nat.mul_le_mul_left (m+2) deny
    omega
  have d := Nat.mul_le_mul_left (m+2) (Nat.succ_le_iff.mpr q)
  rw [Nat.mul_succ] at d
  omega

end Ranked

end
end Voronoi.Paths
