import Voronoi.Tickets.Later

/-!
# Counting by a common color after the two long pairs are served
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

open Branches

variable [LinearOrder τ] [PartialOrder γ]
variable {v₀ w₀ : ι → γ} {rank : γ → τ} {a : Trio ι α}
variable {P : ι → Prop} {N : ℕ} {u : Bool → ι → κ}

/-- Once long pairs move into incomparable cells, they can be
counted jointly with colors of the short pair. The short pair may
instead bring an earlier active interval, in which case its color
will never be needed. -/
theorem by_color (ok : a.Valid I) (ord : Traversal rank)
    (low : ∀ i ∈ I, v₀ i ≤ w₀ i)
    (short : Supply I a.short (rank ∘ v₀) (rank ∘ w₀) P K D)
    (price : ∀ J ⊆ I, (∀ i ∈ J, ¬ P i) → units J a.short f ≤ N)
    (rows : ∀ c, Nonempty (Ends I (rank ∘ v₀) (a.long c) (u c) n m))
    (sep : ∀ c, ∀ ⦃i⦄, i ∈ I → ∀ ⦃j⦄, j ∈ I →
      a.long c i = a.long c j → u c i = u c j → v₀ i ≤ v₀ j → v₀ i = v₀ j)
    (fix : ∀ c, ∀ ⦃i⦄, i ∈ I → ∀ ⦃j⦄, j ∈ I →
      a.long c i = a.long c j → u c i = u c j → v₀ i = v₀ j → f i = f j)
    (local₀ : a.Local I f L) :
    I.card ≤ (K + 2*(n+n) + 2*(n+n)) * (3*(D+m+m)) + (N+n+n)*L := by
  let r := fun c => Classical.choice (rows c)
  have serve (c) := subtree (r c) ord low (sep c)
  obtain ⟨J,s,y,z⟩ := thin ok (fun _ _ => linear _) (fun i h => ord.mono (low i h))
    short (serve false) (serve true)
  have pay (c) (w : ∀ i ∈ J, ¬(r c).early i) : units J (a.long c) f ≤ n := by
    refine (r c).colors s w ?_
    intro i p j q e h g
    exact fix c p q e h (sep c p q e h (ord.between le_rfl g.le g.ge))
  have lim : a.cost J f ≤ N+n+n := Nat.add_le_add (Nat.add_le_add
    (price _ s (fun i h => (z i h).1)) (pay false (fun i h => (z i h).2.1)))
    (pay true (fun i h => (z i h).2.2))
  exact y.trans (Nat.add_le_add_left ((local₀.sub s).count.trans
    (Nat.mul_le_mul_right L lim)) _)

variable [Fintype α]

def combined (b h D K L : ℕ) :=
  (1 + 2*(toll b h+toll b h) + 2*(toll b h+toll b h)) * (3*(K+load b h D+load b h D)) +
    (1+toll b h+toll b h)*L

theorem combined_small {d g t : ℕ → ℕ} (b : ℕ) (u : Small d) (v : Small g) (w : Small t) :
    Small (fun h => combined b h (d h) (g h) (t h)) := by
  have c := (toll_small b).add (toll_small b)
  have z := (Small.const 2).mul c
  have l := load_small b u
  exact ((((Small.const 1).add z).add z).mul ((Small.const 3).mul ((v.add l).add l))).add
    ((((Small.const 1).add (toll_small b)).add (toll_small b)).mul w)

/-- It suffices to bound the number of short records, short colors
and long names separately by N. -/
theorem colors (ok : a.Valid I) (sz : I.card ≤ 2^h) (big : 2 ≤ b) (ord : Traversal rank)
    (low : ∀ i ∈ I, v₀ i ≤ w₀ i)
    (short : Supply I a.short (rank ∘ v₀) (rank ∘ w₀) P N K)
    (price : ∀ J ⊆ I, (∀ i ∈ J, ¬ P i) → units J a.short f ≤ N)
    (size : ∀ c, units I (a.long c) (u c) ≤ N)
    (runs : ∀ c, RunsOf I (rank ∘ v₀) (a.long c) (u c))
    (test : ∀ c, Recurs I (rank ∘ v₀) (a.long c) (u c) b D)
    (sep : ∀ c, ∀ ⦃i⦄, i ∈ I → ∀ ⦃j⦄, j ∈ I →
      a.long c i = a.long c j → u c i = u c j → v₀ i ≤ v₀ j → v₀ i = v₀ j)
    (fix : ∀ c, ∀ ⦃i⦄, i ∈ I → ∀ ⦃j⦄, j ∈ I →
      a.long c i = a.long c j → u c i = u c j → v₀ i = v₀ j → f i = f j)
    (local₀ : a.Local I f L) :
    I.card ≤ N * combined b h D K L := by
  have tables (c) :
      Nonempty (Ends I (rank ∘ v₀) (a.long c) (u c) (toll b h*N) (load b h D)) := by
    obtain ⟨r⟩ := ends sz big (runs c) (test c)
    exact r.larger (Nat.mul_le_mul_left _ (size c)) le_rfl
  exact (by_color ok ord low short price tables sep fix local₀).trans_eq (by unfold combined; ring)

end
end Voronoi.Tickets
