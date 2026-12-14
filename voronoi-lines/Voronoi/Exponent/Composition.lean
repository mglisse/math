import Voronoi.Exponent.Relabel

/-!
# Uniform completion of an arbitrary family of subproblems

Only bounds on depth, number of available graph classes and cost
are shared between leaves. The proofs, auxiliary types and remaining
collections of marks and pairs can be different at each leaf.
-/

namespace Voronoi.Exponent.Count

open Finset
open scoped Classical

variable {α ι ν κ : Type} [DecidableEq α] {V : Finset α}
variable {A A' : α × α → Finset ι} {q h k L B R b c L' B' R' : ℕ} {p : Traces ι ν}

def HasProgram (V : Finset α) (A : α × α → Finset ι) (q h L B R b : ℕ) : Prop :=
  ∃ (ν κ : Type) (p : Traces ι ν) (r : Program V A p κ q h L B R b), r.Finished

def Stage.restrict {S S' : Finset ι} (s : Stage p S h B R b)
    (sub : S' ⊆ S) : Stage p S' h B R b where
  stop := s.stop
  paid := s.paid
  depth := fun _ hi => s.depth _ (sub hi)
  cost := fun _ hi => s.cost _ (sub hi)
  next := by
    intro t v
    obtain ⟨U,W,j,d,step⟩ := s.next t v
    exact ⟨U,W,j,d,fun i hi => step i (sub hi)⟩

def Program.restrict (r : Program V A p κ q h L B R b)
    (sub : ∀ e, A' e ⊆ A e) : Program V A' p κ q h L B R b where
  route e := (r.route e).restrict (sub e)
  G := r.G
  available := r.available
  classes := r.classes
  listed e i hi := r.listed e i (sub e hi)

def Program.longer (r : Program V A p κ q h L B R b)
    (fin : r.Finished) (le : h ≤ k) : Program V A p κ q k L B R b where
  route e := { r.route e with depth := fun i hi => ((r.route e).depth i hi).trans le }
  G := r.G
  available := r.available
  classes := r.classes
  listed e i hi _ := r.listed e i hi (fin e i hi)

namespace HasProgram

theorem restrict (r : HasProgram V A q h L B R b) (sub : ∀ e, A' e ⊆ A e) :
    HasProgram V A' q h L B R b := by
  obtain ⟨_,_,p,r,fin⟩ := r
  exact ⟨_,_,p,r.restrict sub,fun e i hi => fin e i (sub e hi)⟩

theorem grow (r : HasProgram V A q h L B R b) (tall : h ≤ k)
    (codes : L ≤ L') (wide : B ≤ B') (many : R ≤ R') (more : b ≤ c) :
    HasProgram V A q k L' B' R' c := by
  obtain ⟨_,_,p,r,fin⟩ := r
  have g : (r.longer fin tall).Finished := fun e i hi => (fin e i hi).trans_le tall
  exact ⟨_,_,p,(r.longer fin tall).grow wide many more codes,
    (r.longer fin tall).grow_finished g wide many more codes⟩

theorem append [DecidableEq ν] (r : Program V A p κ q h L B R b)
    (next : ∀ v, HasProgram V (r.rest v) q k L' B R c) :
    HasProgram V A q (h+k) (L+L') B R (b+c) := by
  unfold HasProgram at next
  choose μ ξ t s last using next
  let f (v : ν) : μ v ↪ Sigma μ := ⟨Sigma.mk v,sigma_mk_injective⟩
  let g (v : ν) : ξ v ↪ Sigma ξ := ⟨Sigma.mk v,sigma_mk_injective⟩
  let w (v : ν) := (s v).rename (f v) (g v)
  have fin (v : ν) : (w v).Finished := (s v).rename_finished (f v) (g v) (last v)
  exact ⟨_,_,_,r.append w,r.finished_append w fin⟩

theorem terminal {S : Finset α} (small : S.card ≤ 4)
    (edges : ∀ e, ∀ _i ∈ A e, Program.onMark S e.1 e.2) : HasProgram V A q 1 1 B R 0 :=
  ⟨_,_,_,Program.terminal q B R V S small edges,Program.terminal_finished _ _ _ _ _ small edges⟩

theorem empty (none : ∀ e, ∀ i ∈ A e, False) : HasProgram V A q h L B R b := by
  let s (e : α × α) : Stage (Program.point ι) (A e) h B R b :=
    { stop := fun _ => 0
      paid := fun _ _ => False
      depth := fun _ _ => Nat.zero_le _
      cost := fun i hi => (none e i hi).elim
      next := by
        intro t v
        exact ⟨∅,∅,by simp,by simp,fun i hi => (none e i hi).elim⟩ }
  let r : Program V A (Program.point ι) Empty q h L B R b :=
    { route := s
      G := fun _ a => a.elim
      available := fun _ _ => ∅
      classes := ⟨fun _ a => a.elim,fun _ a => a.elim,by simp,fun _ a => a.elim⟩
      listed := fun e i hi => (none e i hi).elim }
  exact ⟨_,_,_,r,fun e i hi => (none e i hi).elim⟩

end HasProgram
end Voronoi.Exponent.Count
