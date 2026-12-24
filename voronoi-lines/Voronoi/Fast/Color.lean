import Voronoi.Fast.Rising

/-!
# Breaking color ties consistently across tests
-/

namespace Voronoi.Fast

open Compression Finset Log Log.Cut Log.Cut.Overlap
open scoped Classical
noncomputable section

variable {α β ι : Type} {k r n b t h H M i j l d m : ℕ}
variable {V : Bool → α → β} {E F S T : Finset α}
variable {P : α → α → Prop} {a : Bool} {e f g x y z : α}
variable {c : α → ℕ} {Y : Track α} {Z : Bool → ℕ → α → α}
variable {C : ι → α → α → Prop} {U W : Finset ι}
variable {L R : Bool → α → α} {D : ι → α → ℕ}
variable {N B A : ℕ}

def earlier (c : α → ℕ) (e f : α) := c e < c f ∨ (c e = c f ∧ WellOrderingRel e f)

theorem wins (D : ι → α → ℕ) : Tournament (fun i => earlier (D i)) where
  diff i e f x := by
    rintro rfl
    exact x.elim (lt_irrefl _) (fun y => irrefl _ y.2)
  reverse i e f ne := by
    constructor
    · rintro (t|⟨t,r⟩) (l|⟨l,w⟩)
      · exact t.not_gt l
      · exact t.ne l.symm
      · exact l.ne t.symm
      · exact asymm r w
    intro n
    rcases lt_trichotomy (D i e) (D i f) with lt|eq|gt
    · exact .inl lt
    · exact .inr ⟨eq,(trichotomous_of WellOrderingRel e f).resolve_right (fun b =>
        b.elim ne (fun q => n (.inr ⟨eq.symm,q⟩)))⟩
    exact (n (.inl gt)).elim

def ascend (c : α → ℕ) (e f : α) := c e < c f

theorem Arm.replace {Q : α → α → Prop} (d : Arm V S P e a n f)
    (u : ∀ ⦃a e f⦄, e ∈ S → f ∈ S → V a e = V a f → P e f → Q e f) :
    Arm V S Q e a n f := by
  induction d with
  | start m => exact .start m
  | step m x l t ih => exact .step m x (u m t.root x l) ih

structure Proper (V : Bool → α → β) (S : Finset α) (c : α → ℕ) (h M : ℕ) : Prop where
  cap : ∀ ⦃e⦄, e ∈ S → c e ≤ M
  adjacent : ∀ ⦃a e f⦄, e ∈ S → f ∈ S → V a e = V a f → e ≠ f → c e ≠ c f
  arms : ∀ ⦃n e a f g⦄, n ≤ h → Arm V S (ascend c) e a n f →
    Arm V S (ascend c) e (!a) (n+1) g → c f < c g

theorem Proper.clear (p : Proper V S c h M) : Clear V S (earlier c) c h M := by
  have t ⦃a e f⦄ (m : e ∈ S) (n : f ∈ S) (eq : V a e = V a f)
      (z : earlier c e f) : ascend c e f := by
    rcases z with t|⟨y,r⟩
    · exact t
    · exact (p.adjacent m n eq (fun e => by subst e; exact irrefl _ r) y).elim
  exact ⟨p.cap,t,fun _ _ _ _ _ l f g => p.arms l (f.replace t) (g.replace t)⟩

end
end Voronoi.Fast
