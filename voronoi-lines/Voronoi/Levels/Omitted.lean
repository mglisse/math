import Voronoi.Levels.Vertices

/-!
# The summed cost of level points with enough distinct feet
-/

namespace Voronoi.Levels

open Exponent Exponent.Nearest Arbitrary Set Filter Finset
open scoped Classical Topology

variable {α : Type} {L B : α → Site R3} {S T U V : Finset α}
variable {i j k l : α} {x y z p v o : R3} {t r s : ℝ} {a b d m n G : ℕ}

variable [Fintype α] {P : Finset R3} {A : Finset (R3 × R3)} {E : Finset ((R3 × R3) × α)}
  {a : R3 × R3}

open Draw

section Copies

variable {β : Type} (D : Finset β) (F : β → Finset α)

noncomputable def copies := (D ×ˢ Finset.univ).filter (fun a => a.2 ∈ F a.1)

theorem mem_copies {e : β × α} : e ∈ copies D F ↔ e.1 ∈ D ∧ e.2 ∈ F e.1 := by
  simp only [copies,mem_filter,mem_product,Finset.mem_univ,and_true]

theorem card_copies : (copies D F).card = ∑ a ∈ D, (F a).card := by
  rw [copies,card_filter,sum_product]
  refine sum_congr rfl fun a _ => ?_
  simp only [sum_boole,Nat.cast_id]
  congr 1
  ext
  simp

end Copies

variable (c : Allowance (Fintype.card α) d G) (h : Ends L P A)
  (rich : ∀ a ∈ A, Enough L a)

include c h rich in
theorem Ends.extras_count :
    (copies A (extras L)).card ≤ 2 * (d * (G * (Fintype.card α)^2)) := by
  have pos (e) (m : e ∈ copies A (extras L)) :
      0 < (pool L e.1).card ∧ (pool L e.1).card ≤ Fintype.card α :=
    ⟨card_pos.mpr ⟨e.2,mem_union_right _ ((mem_copies _ _).mp m).2⟩,card_le_univ _⟩
  apply geometric_bins pos
  intro b p l E sub s
  have g : Trials E (fun e => pool L e.1) 1 (Success (b:=b) L P) := by
    refine ⟨p,le_rfl,s,?_⟩
    intro e m
    obtain ⟨u,v⟩ := (mem_copies _ _).mp (sub m)
    exact (h.point _ u).test (rich _ u) v b
  have f (q : α → Color b) : (hits E (Success L P) q).card ≤
      (4 * G) * (kept Finset.univ q).card^2 :=
    h.successes c.generic (fun _ m => ((mem_copies _ _).mp
      (sub (mem_hits.mp m).1)).1) q (fun _ m => (mem_hits.mp m).2)
  have t := g.quartets (V:=Finset.univ) (by rwa [card_univ]) f
  rw [card_univ] at t
  exact t.trans ((le_of_eq (by ring : _ =
    (1288*factor) * (G * (Fintype.card α)^2))).trans
      (Nat.mul_le_mul_right _ (c.sample (by decide))))

include c h rich in
theorem Ends.many :
    ∑ a ∈ A, mult L a.2 ≤ 14 * (d * (G * (Fintype.card α)^2)) := by
  have g (a) (m : a ∈ A) : mult L a.2 ≤ 7 * (extras L a).card := by
    rw [(h.point a m).extra.2]
    omega
  have p := Finset.sum_le_sum g
  rw [← Finset.mul_sum,← card_copies] at p
  exact p.trans ((Nat.mul_le_mul_left 7 (extras_count c h rich)).trans_eq (by ring))

end Voronoi.Levels
