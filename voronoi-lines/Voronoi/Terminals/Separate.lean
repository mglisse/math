import Voronoi.Terminals.Windows

/-!
# Each end loses at most one set of exceptional layers
-/

namespace Voronoi.Terminals

open Finset Fast Homogeneous Cohesion
open scoped Classical
noncomputable section

variable {α β γ ι : Type} {S T E F G : Finset α} {P Q : α → α → Prop}
variable {W J I : Finset ι} {C : ι → α → α → Prop} {D : ι → α → ℕ}
variable {m n h d b k i M r : ℕ} {a : Bool} {V : Bool → α → β} {U : Bool → α → γ}
variable {e f g x y z : α} {c : α → ℕ} {j : ι}
variable {lo hi : Bool → α → α} {Y : Bool → α → Finset α} {L : Bool → Finset ι}
variable {δ : Type} {Z : Bool → α → δ}

/-- It suffices to test a single pair from any one nontrivial group
on this side. The mask is shared by all groups. -/
theorem mask_loss (p : Basis V E W D P k h M) (q : Refines V E U F)
    (u : Window V E U F W D P n lo hi) (t : n ≤ h)
    (r : Split U F G (apart P D lo hi) W Y L) (s : G.Nonempty) (a : Bool) :
    (W \ L a).card ≤ k := by
  obtain ⟨e,m⟩ := s
  have b := r.star m a
  obtain ⟨x,l,y,w,ne⟩ := one_lt_card.mp b.size
  refine le_of_not_gt fun many => ?_
  have good ⦃x y⦄ (v : x ∈ Y a e) (z : y ∈ Y a e) (xy : P x y) : False := by
    have d := q.same (b.sub v) (b.sub z) (b.center v z)
    obtain ⟨j,f,o⟩ := p.pair t d xy (u.right (b.sub v) _) (u.left (b.sub z) _)
      sdiff_subset many
    have g := (r.pattern m a).anti (mem_sdiff.mp f).1 (mem_sdiff.mp f).2
    have e' : x ≠ y := by
      rintro rfl
      exact p.agree.strict.diff (q.sub (b.sub v)) xy
    exact g v z e' ⟨xy,o⟩
  exact (p.agree.total ne).elim (good l w) (good w l)

def DisjointEnds (U : Bool → α → γ) (F : Finset α) (W : Finset ι)
    (D : ι → α → ℕ) (P : α → α → Prop) (lo hi : Bool → α → α) :=
  ∀ ⦃e f a⦄, e ∈ F → f ∈ F → U a e = U a f → P e f →
    ∀ ⦃i⦄, i ∈ W → D i (hi (!a) e) < D i (lo (!a) f)

theorem disjoint_ends (p : Strict F P)
    (r : Split U F G (apart P D lo hi) W Y L) :
    DisjointEnds Y G (L false ∩ L true) D P lo hi := by
  intro e f a x y eq b i w
  have l : i ∈ L a := by
    cases a
    · exact (mem_inter.mp w).1
    exact (mem_inter.mp w).2
  have ne : e ≠ f := by
    rintro rfl
    exact p.diff (r.sub x) b
  have z := (r.same x y eq ne (r.use a l)).mp l
  exact (z.resolve_right fun q =>
    p.diff (r.sub x) (p.step (r.sub x) (r.sub y) (r.sub x) b q.1)).2

end
end Voronoi.Terminals
