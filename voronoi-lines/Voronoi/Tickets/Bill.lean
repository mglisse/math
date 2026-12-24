import Voronoi.Tickets.Cut

/-!
# From the recurring graph test to intervals with their two served ends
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

variable [LinearOrder τ] {R : Book α τ}

theorem assign (offer : ∀ i ∈ I, R.offers (p i) (e i).1 (e i).2) :
    ∃ (d : ι → Bool) (t : ι → τ), ∀ i ∈ I, (t i,flip (d i) (e i)) ∈ R.here (p i) := by
  have pick (i : ι) : ∃ (d : Bool) (t : τ), i ∈ I → (t,flip d (e i)) ∈ R.here (p i) := by
    by_cases q : i ∈ I
    · obtain ⟨r,h,a⟩ := offer _ q
      obtain ⟨d,w⟩ := same_pair a
      exact ⟨d,r.1,fun _ => by rwa [w]⟩
    exact ⟨false,p i,fun m => (q m).elim⟩
  choose d t u using pick
  exact ⟨d,t,u⟩

def toll (b h : ℕ) := 2*(cells b h + 1)

theorem toll_small (b : ℕ) : Small (toll b) :=
  (Small.const _).mul ((cells_small b).add (Small.const _))

theorem Ends.larger (a : Ends I p e k n D) (u : n ≤ m) (v : D ≤ K) :
    Nonempty (Ends I p e k m K) :=
  ⟨{ a with size := a.size.trans u, degree := fun t x => (a.degree t x).trans v }⟩

variable [Fintype α]

/-- Endpoints of the actual requests of one name are enough, including
a possibly dense set of pairs that occur at a single time. -/
theorem ends (sz : I.card ≤ 2^h) (q : 2 ≤ b) (runs : RunsOf I p e k)
    (test : Recurs I p e k b D) :
    Nonempty (Ends I p e k (toll b h * (I.image fun i => (e i,k i)).card) (load b h D)) := by
  obtain ⟨R,size,lim,cov⟩ := calendar sz (by omega : 0 < b) (runs.unique q) test
  obtain ⟨d,t,w⟩ := assign cov
  obtain ⟨u⟩ := cut runs d w lim
  apply u.larger _ le_rfl
  unfold toll
  rw [mul_assoc,add_mul,one_mul]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_right size _)

end
end Voronoi.Tickets
