import Voronoi.CellLists.Clock

/-!
# From an event bound to a list of intervals
-/

namespace Voronoi.CellLists

open Finset Timeline Tickets Branches Runs
open scoped Classical
noncomputable section

variable {α β γ δ ι κ τ ν : Type}
variable {I J : Finset ι} {i j u v : ι}
variable {p q : ι → γ} {e : ι → α × α} {k : ι → κ}
variable {x y : ι → τ} {w w' : γ → τ}
variable {b n C D K L h m N F : ℕ}

variable [Fintype α] [LinearOrder τ]

theorem calendar (p : Pays I e x (units I e k) C D) :
    ∃ R : Book α τ, R.rows.card ≤ 16*(C+1)*units I e k ∧
      R.degree (CellLists.load D) ∧ ∀ i ∈ I, R.offers (x i) (e i).1 (e i).2 := by
  rcases I.eq_empty_or_nonempty with z|z
  · subst I
    exact ⟨⟨∅,fun _ _ => ∅⟩,by simp,fun _ _ => Nat.zero_le _,by simp⟩
  let T := I.image x
  letI : Nonempty ↥T := (z.image x).to_subtype
  obtain ⟨r,l⟩ := next_time (z.image x)
  let t (i : ι) := r (x i)
  have val (i) (m : i ∈ I) : (t i).val = x i := by
    obtain ⟨u,v⟩ := l (x i) ⟨_,mem_image_of_mem x m⟩ le_rfl
    exact le_antisymm v u
  have b := p _ t (canonical val)
  have pos : 0 < (C+1)*units I e k :=
    Nat.mul_pos (Nat.succ_pos _) (card_pos.mpr (z.image _))
  have g : Rounding.Budget (entries I e t) ((C+1)*units I e k) D :=
    fun _ _ s h => (b s h).trans (Nat.add_le_add_right
      (Nat.mul_le_mul_right _ (Nat.le_succ C)) _)
  obtain ⟨R,d,u,c⟩ := simultaneous g pos
  refine ⟨expand R r,card_image_le.trans (d.trans_eq (mul_assoc ..).symm),fun t x => u (r t) x,?_⟩
  intro i m
  have v : t i ∈ entries I e t (e i) := mem_entries.mpr ⟨i,m,rfl,rfl⟩
  have j := restore l (c _ _ _ v)
  rwa [val i m] at j

end
end Voronoi.CellLists
