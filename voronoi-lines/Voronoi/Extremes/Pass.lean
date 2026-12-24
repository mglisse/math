import Voronoi.Extremes.All

/-!
# Removing all exceptional walks on the chosen layer
-/

namespace Voronoi.Extremes

open Finset Fast Homogeneous Cohesion Terminals
open scoped Classical
noncomputable section

variable {α β γ ι : Type} {S T E F G : Finset α} {P Q : α → α → Prop}
variable {W J I : Finset ι} {C : ι → α → α → Prop} {D : ι → α → ℕ}
variable {m n h d b k i M r : ℕ} {a : Bool} {V : Bool → α → β} {U : Bool → α → γ}
variable {e f g x y z : α} {c : α → ℕ} {j : ι}
variable {lo hi : Bool → α → α} {Y : Bool → α → Finset α} {L : Bool → Finset ι}
variable {δ : Type} {Z : Bool → α → δ}

theorem pass (s : G ⊆ F) (t : ∀ ⦃x y⦄, x ≠ y → P x y ∨ P y x)
    (q : ∀ e ∈ G, good U F P M e (h+1) c) : Proper U G c h M := by
  have cmp ⦃a e f⦄ (m : e ∈ G) (n : f ∈ G) (l : U a e = U a f)
      (w : P e f) : c e < c f :=
    (q e m 0 (Nat.succ_pos _) (!a)).2 (.start (s m))
      (.step (s m) (by rwa [Bool.not_not]) w (.start (s n)))
  have read ⦃a e f⦄ (m : e ∈ G) (n : f ∈ G) (l : U a e = U a f)
      (w : ascend c e f) : P e f :=
    (t (show e ≠ f from fun z => (ne_of_lt w) (congrArg c z))).resolve_right
      fun x => (cmp n m l.symm x).not_ge (le_of_lt w)
  refine ⟨fun _ m => (q _ m 0 (Nat.succ_pos _) false).1,?_,?_⟩
  · intro a e f m n l ne
    exact (t ne).elim (fun w => (cmp m n l w).ne) (fun w => (cmp n m l.symm w).ne')
  intro n e a f g r x y
  exact (q e x.root n (Nat.lt_succ_of_le r) a).2 ((x.replace read).mono s)
    ((y.replace read).mono s)

/-- In an initially dense graph we have found a dense graph on copies
with all fast walks through the chosen order excluded simultaneously. -/
theorem obtain_layer (p : Basis V E W D P k h M)
    (s : (h+1)*(2*k)+(h+1)*(2*k) < W.card) (w : W.card ≤ b)
    (z : Terminals.cost b (b*d) (h+1) * vertices V E < E.card) :
    ∃ (δ : Type) (G : Finset α) (Z : Bool → α → δ) (i : ι),
      Refines V E Z G ∧ i ∈ W ∧ Proper Z G (D i) h M ∧ d * vertices Z G < G.card := by
  obtain ⟨δ,F,U,I,r,v,l,u,t⟩ := descent p w z
  obtain ⟨i,m,G,a,c,e⟩ := subset (p.layers v) u (by omega) t ((card_le_card v).trans w)
  exact ⟨_,G,U,i,r.restrict a,v m,pass a p.agree.total e,c⟩

end
end Voronoi.Extremes
