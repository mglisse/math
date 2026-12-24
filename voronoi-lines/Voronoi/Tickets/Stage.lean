import Voronoi.Tickets.Bands

/-!
# One test or three tests with a local bound inside each time
-/

namespace Voronoi.Tickets

open Finset Timeline Repetition Runs
open scoped Classical
noncomputable section

variable {α β γ δ ι κ τ ν : Type}
variable {I J : Finset ι} {i j u v : ι}
variable {p : ι → τ} {e : ι → α × α} {k : ι → κ}
variable {f : ι → β} {g : ι → γ} {w : ι → δ}
variable {b n D K L h m : ℕ}

variable [LinearOrder τ] {a : Trio ι α} {N : ℕ}

theorem units_constant (I : Finset ι) (e : ι → α × α) (c : κ) :
    units I e (fun _ => c) ≤ (I.image e).card :=
  Knows.card (fun _ _ _ _ h => Prod.ext h rfl)

theorem single_run (I : Finset ι) (p : ι → τ) (e : ι → α × α) (c : κ) :
    RunsOf I p e (fun _ => c) := fun _ _ _ _ _ _ _ _ _ _ _ => rfl

theorem single_name (I : Finset ι) (p : ι → τ) (e : ι → α × α) (c : κ) (q : 0 < b) :
    Unique I p e (fun _ => c) b :=
  fun _ _ _ _ _ l r _ => ((l ⟨0,q⟩).2.2).symm.trans (r ⟨0,q⟩).2.2

def each (b h D L : ℕ) := cells b h * (3*(load b h D + load b h D + load b h D)+6*L)

def one (b h D L : ℕ) := (cells b h + 1 + 1) * (3*load b h D+6*L)

theorem each_small {d t : ℕ → ℕ} (b : ℕ) (u : Small d) (v : Small t) :
    Small (fun h => each b h (d h) (t h)) := by
  have l := load_small b u
  exact (cells_small b).mul (((Small.const 3).mul ((l.add l).add l)).add ((Small.const 6).mul v))

theorem one_small {d t : ℕ → ℕ} (b : ℕ) (u : Small d) (v : Small t) :
    Small (fun h => one b h (d h) (t h)) :=
  (((cells_small b).add (Small.const 1)).add (Small.const 1)).mul
    (((Small.const 3).mul (load_small b u)).add ((Small.const 6).mul v))

variable [Fintype α]

theorem stage (ok : a.Valid I) (size : I.card ≤ 2^h) (big : 0 < b)
    (test : ∀ r, Recurs I p (a.pair r) (fun _ => ()) b D)
    (local₀ : a.Local I p L) : I.card ≤ a.width I * each b h D L := by
  have serve (r) : Supply I (a.pair r) p p (fun _ => False)
      (cells b h * (I.image (a.pair r)).card) (load b h D) :=
    (direct size big (single_name _ _ _ _ big) (test r)).mono
      Subset.rfl (fun _ _ => id) (Nat.mul_le_mul_left _ (units_constant ..)) le_rfl
  refine (count_at ok (fun _ _ => linear _) (serve none)
    (serve (some false)) (serve (some true)) local₀).trans_eq ?_
  unfold Trio.width each
  change (cells b h * (I.image a.short).card + cells b h * (I.image (a.long false)).card +
    cells b h * (I.image (a.long true)).card) * _ = _
  ring

theorem short (ok : a.Valid I) (size : I.card ≤ 2^h) (big : 0 < b)
    (list₀ : units I a.short k ≤ N) (list₁ : ∀ c, units I (a.long c) p ≤ N)
    (names : Unique I p a.short k b) (test : Recurs I p a.short k b D)
    (local₀ : a.Local I p L) : I.card ≤ N * one b h D L := by
  have sh := direct size big names test
  have c := count_at ok (fun _ _ => linear _) sh
    (at_point I p (a.long false)) (at_point I p (a.long true)) local₀
  exact c.trans ((Nat.mul_le_mul_right _
    (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ list₀) (list₁ false))
      (list₁ true))).trans_eq (by unfold one; ring))

end
end Voronoi.Tickets
