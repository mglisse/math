import Voronoi.FineLists.Coarse

/-!
# A direct list of times on the short pair
-/

namespace Voronoi.FineLists

open Finset Depot Timeline Tickets Branches Lanes
open scoped Classical
noncomputable section

variable {α β γ δ ι κ τ ν : Type}
variable {I J : Finset ι} {i j u v : ι}
variable {p q r s : ι → γ} {e : ι → α × α} {k : ι → κ}
variable {f : ι → β} {w w' : γ → τ} {a : Trio ι α}
variable {b n D K L h m F N : ℕ}

variable [PartialOrder γ] [LinearOrder τ] [Fintype α]
variable {P : ι → Prop} {d : ι → γ} {tag : Bool → ι → κ}
variable {U : Finset ι} {G : ι → Prop} {A : Bool → ι → γ}
variable {t : ι → γ} {C : ι → ι → Prop} {a₀ : Bool → ι → γ}
variable {R : ι → ι → Prop} {B : ℕ}
open Fine (map_record shortCost transform served split restricted fee Ready expense before)

theorem direct {x : ι → τ} (size : I.card ≤ 2^h) (al : RunLists.Cost B h b D N)
    (one : Tickets.Unique I x e k b) (test : RunLists.Test I x e R h b D)
    (rel : ∀ i ∈ I, ∀ j ∈ I, e i = e j → k i = k j → R i j) :
    Supply I e x x (fun _ => False) (N*units I e k) N := by
  obtain ⟨r,z,d,u⟩ := CellLists.calendar (test.of_unique size al.big one rel)
  have q : 16*(LocalGrid.price b h+1) ≤ N := by
    have := al.toll
    unfold CellLists.toll at this
    omega
  refine ⟨r,z.trans (Nat.mul_le_mul_right _ q),?_,fun i m => ⟨Tickets.point (u i m),False.elim⟩⟩
  exact fun t a => (d t a).trans al.load

theorem short {x : ι → τ} (ok : a.Valid I) (sz : I.card ≤ 2^h) (al : RunLists.Cost B h b D N)
    (price : units I a.short k ≤ K) (long : ∀ c, units I (a.long c) x ≤ K)
    (one : Tickets.Unique I x a.short k b) (test : RunLists.Test I x a.short R h b D)
    (rel : ∀ i ∈ I, ∀ j ∈ I, a.short i = a.short j → k i = k j → R i j)
    (local₀ : a.Local I x N) :
    I.card ≤ K*shortCost N := by
  have sh := direct sz al one test rel
  have u := count_at ok (fun _ _ => linear _) sh
    (at_point I x (a.long false)) (at_point I x (a.long true)) local₀
  exact u.trans ((Nat.mul_le_mul_right _
    (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ price) (long false))
      (long true))).trans_eq (by unfold shortCost; ring))

end
end Voronoi.FineLists
