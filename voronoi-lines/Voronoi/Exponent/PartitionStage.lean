import Voronoi.Exponent.ProgramCount

/-!
# Ordinary partitions and changes of allowances

Cuts into a bounded or polylogarithmic number of parts use one
level. They introduce no stop graph, and cost no paid step.
-/

namespace Voronoi.Exponent.Count

open Finset
open scoped Classical

variable {α ι ν κ : Type*} [DecidableEq α] {V : Finset α} {A : α × α → Finset ι}
variable {p : Traces ι ν} {h B R b L q : ℕ}

namespace Stage

def grow {S : Finset ι} (s : Stage p S h B R b) {B' R' b' : ℕ}
    (wide : B ≤ B') (many : R ≤ R') (more : b ≤ b') :
    Stage p S h B' R' b' where
  stop := s.stop
  paid := s.paid
  depth := s.depth
  cost i hi := (s.cost i hi).trans more
  next := by
    intro t v
    obtain ⟨F,G,c,d,g⟩ := s.next t v
    exact ⟨F,G,c.trans many,d.trans wide,g⟩

end Stage

namespace Program

def partition (f : ι → ν) : Traces ι (Option ν) where
  node t i := if t = 0 then none else some (f i)
  earlier := by
    intro i j t d le eq
    by_cases z : t = 0
    · simp [z]
    · have a : d ≠ 0 := by omega
      simpa only [if_neg a,if_neg z] using eq
  root := none
  start _ := rfl

noncomputable def send (f : ι → ν) (S : Finset ι) (B : ℕ)
    (small : (S.image f).card ≤ R) : Stage (partition f) S 1 B R 0 where
  stop _ := 1
  paid _ _ := False
  depth _ _ := le_rfl
  cost _ _ := by simp [Step.remaining]
  next := by
    intro t _
    refine ⟨(S.image f).image some,∅,card_image_le.trans small,by simp,?_⟩
    intro i hi _ _
    exact .inl (mem_image_of_mem _ (mem_image_of_mem _ hi))

noncomputable def split (f : ι → ν) (V : Finset α) (B q : ℕ)
    (small : ∀ e, ((A e).image f).card ≤ R) :
    Program V A (partition f) Empty q 1 0 B R 0 where
  route e := send f (A e) B (small e)
  G _ c := c.elim
  available _ _ := ∅
  classes := ⟨fun _ c => c.elim,fun _ c => c.elim,by simp,fun _ c => c.elim⟩
  listed _ _ _ a := (lt_irrefl 1 a).elim

def grow (r : Program V A p κ q h L B R b) {B' R' b' L' : ℕ}
    (wide : B ≤ B') (many : R ≤ R') (more : b ≤ b') (codes : L ≤ L') :
    Program V A p κ q h L' B' R' b' where
  route e := (r.route e).grow wide many more
  G := r.G
  available := r.available
  classes := ⟨r.classes.graph,r.classes.excluded,fun v x => (r.classes.budget v x).trans codes,
    r.classes.active⟩
  listed := r.listed

theorem grow_finished (r : Program V A p κ q h L B R b) (fin : r.Finished)
    {B' R' b' L' : ℕ} (wide : B ≤ B') (many : R ≤ R') (more : b ≤ b') (codes : L ≤ L') :
    (r.grow wide many more codes).Finished := fin

end Program
end Voronoi.Exponent.Count
