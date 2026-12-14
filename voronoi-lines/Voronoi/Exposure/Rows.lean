import Voronoi.Exposure.Loss
import Voronoi.Exponent.Recenter

/-!
# Keeping the first usable row for inner witnesses
-/

namespace Voronoi.Exposure

open Finset Exponent Exponent.Nearest Set Filter
open scoped Classical Topology
noncomputable section

variable {α : Type} {L B : α → Site R3} {S T U V : Finset α}
variable {i j k l : α} {x y z p v w e : R3} {t r s : ℝ} {a b d m n G : ℕ}

open Count Local

variable {κ ε δ t : ℝ} {O T P U X : R3} {A : Annuli n κ}

theorem choose_rows {V : Finset (Fin n)} {P : Fin n → Prop}
    (few : Reach.Usually a P) (enough : m+a ≤ V.card) :
    ∃ t : Fin m ↪o Fin n, ∀ k, t k ∈ V ∧ P (t k) := by
  have bound : (V.filter fun i => ¬P i).card ≤ a :=
    (Finset.card_le_card (filter_subset_filter _ (subset_univ _))).trans few
  have e := card_filter_add_card_filter_not (s:=V) P
  obtain ⟨U,sub,eq⟩ := le_card_iff_exists_subset_card.mp (show m ≤ (V.filter P).card by omega)
  exact ⟨U.orderEmbOfFin eq,fun k =>
    mem_filter.mp (sub (orderEmbOfFin_mem U eq k))⟩

theorem row_dist (unit : ‖T‖ = 1) (pos : 0 < t) (small : δ ≤ 1/2)
    (a : Along O T X t δ) : t/2 ≤ ‖X-O‖ ∧ ‖X-O‖ ≤ 2*t := by
  have q := (abs_norm_sub_norm_le (X-O) (t • T)).trans a
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos pos,unit,mul_one] at q
  constructor <;> linarith only [(abs_le.mp q).1,(abs_le.mp q).2,
    mul_le_mul_of_nonneg_right small pos.le,pos]

def row (A : Annuli n κ) (O T X : R3) (δ : ℝ) (k : Fin n) :=
  ∃ t ∈ Icc (A.lo k) (A.hi k), Along O T X t δ

theorem step_unique (f : Fine A δ) (pos : 0 < δ) (small : δ ≤ 1/2)
    (unit : ‖T‖ = 1) {i j : Fin n} (u : row A O T X δ i) (v : row A O T X δ j) :
    i = j := by
  have pk : 0 < κ := pos_of_mul_pos_right
    (lt_of_lt_of_le (by norm_num) f.1) (sq_nonneg _)
  have g : 8 ≤ κ := f.1.trans (mul_le_of_le_one_left pk.le
    (pow_le_one₀ pos.le (by linarith only [small])))
  have no (i j) (u : row A O T X δ i) (v : row A O T X δ j) : ¬ i < j := by
    intro lt
    obtain ⟨t,z,a⟩ := u
    obtain ⟨r,y,b⟩ := v
    have l := row_dist unit ((A.lo_pos i).trans_le z.1) small a
    have h := row_dist unit ((A.lo_pos j).trans_le y.1) small b
    linarith only [A.gaps lt,l.2,h.1,z.2,y.1,A.hi_pos i,
      mul_le_mul_of_nonneg_right g (A.hi_pos i).le]
  exact le_antisymm (not_lt.mp (no j i v u)) (not_lt.mp (no i j u v))

/-- The selected first row is a core, and only the later rows
need to retain the slope comparisons used in the display. -/
def suffix (A : Annuli n κ) (p : 0 < κ) (t : Fin (m+1) ↪o Fin n) : Annuli m (κ/4) where
  core := 4*A.hi (t 0)
  lo i := A.lo (t i.succ)
  hi i := A.hi (t i.succ)
  core_pos := mul_pos (by norm_num) (A.hi_pos _)
  lo_pos _ := A.lo_pos _
  valid _ := A.valid _
  near i := by linarith only [A.gaps (t.strictMono (Fin.succ_pos i))]
  gaps i j h := by
    linarith only [A.gaps (t.strictMono (Fin.succ_lt_succ_iff.mpr h)),
      mul_pos p (A.hi_pos (t i.succ))]

theorem fine_suffix (f : Fine A δ) (p : 0 < κ) (t : Fin (m+1) ↪o Fin n)
    (pos : 0 < δ) (large : 2*δ ≤ ε) : Fine (suffix A p t) ε := by
  refine ⟨?_,fun i => (f.2 (t i.succ)).trans (by linarith only [large,pos])⟩
  have e := pow_le_pow_left₀ (by linarith only [pos] : 0 ≤ 2*δ) large 2
  linarith only [f.1,mul_le_mul_of_nonneg_right e p.le]

end
end Voronoi.Exposure
