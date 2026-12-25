import Voronoi.LocalWindows.Copies

/-!
# Dividing the times for each name into complete groups
-/

namespace Voronoi.LocalWindows

open Finset Timeline RankWords Endpoint
open scoped Classical
noncomputable section

variable {α β γ ι : Type} [LinearOrder ι]
variable {A : γ → Finset ι} {E : Finset γ} {f : γ → α × α} {P : α → Finset ι}
variable {p q s : Finset ι} {t v : ι}
variable {i j k L b D N M C : ℕ} {z w : Word k} {Q : ℕ → Finset (Word k)}
variable {r u : Fin (k+1) → ι} {x : Fin L → ι}
variable {U : α → Finset (Word k)} {Z : Type} [Fintype Z]
variable {e : Z → γ} {X : Fin b → Z → ι} {V : Bool → Z → β}

abbrev Groups (E : Finset γ) (A : γ → Finset ι) (L : ℕ) :=
  Σ e : E, Fin ((A e.val).card / L)

omit [LinearOrder ι] in
theorem cardinal (E : Finset γ) (A : γ → Finset ι) (L : ℕ) :
    Fintype.card (Groups E A L) = ∑ e ∈ E, (A e).card / L := by
  unfold Groups
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  exact sum_coe_sort _ (fun e => (A e).card / L)

def stamp (z : Groups E A L) (i : Fin L) : Fin (A z.1.val).card :=
  ⟨z.2.val*L+i.val,by
    have d := Nat.mul_le_mul_right L z.2.isLt
    rw [Nat.succ_mul] at d
    exact (Nat.add_lt_add_left i.isLt _).trans_le (d.trans (Nat.div_mul_le_self ..))⟩

def appearance (z : Groups E A L) (i : Fin L) :=
  (A z.1.val).orderEmbOfFin rfl (stamp z i)

theorem rise (z : Groups E A L) : StrictMono (appearance z) := by
  intro i j h
  exact ((A z.1.val).orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr
    (Nat.add_lt_add_left (show i.val < j.val from h) _))

theorem ahead (e : E) {u v : Fin ((A e.val).card / L)} (a : u < v) :
    Before (appearance (E:=E) (A:=A) (L:=L) ⟨e,u⟩) (appearance ⟨e,v⟩) := by
  intro i j
  apply ((A e.val).orderEmbOfFin rfl).strictMono
  apply Fin.mk_lt_mk.mpr
  have b := Nat.mul_le_mul_right L (show u.val+1 ≤ v.val from a)
  rw [Nat.add_mul,one_mul] at b
  exact (Nat.add_lt_add_left i.isLt _).trans_le (b.trans (Nat.le_add_right _ _))

theorem nonoverlap (u v : Groups E A L) (e : u.1.val = v.1.val) (c : u ≠ v) :
    Before (appearance u) (appearance v) ∨ Before (appearance v) (appearance u) := by
  obtain ⟨i,s⟩ := u
  obtain ⟨j,t⟩ := v
  obtain rfl : i = j := Subtype.ext e
  rcases lt_or_gt_of_ne (show s ≠ t by rintro rfl; exact c rfl) with w|w
  · exact Or.inl (ahead i w)
  exact Or.inr (ahead i w)

end
end Voronoi.LocalWindows
