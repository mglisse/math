import Voronoi.Easy.Subtype
import Voronoi.Needle.Tested

/-!
# All easy triples with a fixed set of three colors
-/

namespace Voronoi.Easy

open Finset Exponent Exponent.Count Nearest Arbitrary Shadow Germ Bisectors Links
open scoped Classical
noncomputable section

variable {α : Type} {L : α → Site R3} {S T W : Finset α} {i j k l : α}
variable {Y : R3} {d h : ℝ} {a b x y : Site R3}
variable [LinearOrder α] [Fintype α] {M F G : Finset (Finset α)}
variable {X : Finset α → R3} {c : α → Fin 4} {e : α × α}
variable {n m r s p D : ℕ} {f : ℕ → ℕ}

open Exponent.Budget Orders

theorem charge (t : Triangle L G X c) (u : ∀ T ∈ G, Simple L T (X T))
    {A : Finset (Fin 4)} (keep : ∀ T ∈ G, T.image c = A) (size : A.card = 1+2)
    (l : Arbitrary.Distinct L) (a : Fintype.card α ≤ n)
    (v : Guard.Pays (χ:=some Germ.limit) Admissible f)
    (bound : ∀ h ≤ levels n, f h ≤ D) :
    G.card ≤ D*(support G).card := by
  rcases G.eq_empty_or_nonempty with z|⟨J,g⟩
  · simp [z]
  obtain ⟨y,w⟩ := Subsets.restrict_colors (Needle.checks t Subset.rfl) t.weak t.colors keep size
  let pred := fun x => c x ∈ A
  have inside (i) (m : i ∈ G) (x) (s : x ∈ i) : pred x := by
    change c x ∈ A
    rw [← keep i m]
    exact mem_image_of_mem _ s
  have pos : 1 ≤ Fintype.card (Subtype pred) := by
    obtain ⟨x,hx⟩ := card_pos.mp (by rw [t.size _ g]; decide : 0 < J.card)
    exact Fintype.card_pos_iff.mpr ⟨⟨x,inside J g x hx⟩⟩
  let S : Sample R3 (some Germ.limit) := ⟨Subtype pred,pos,fun x => L x.val,
    fun i j ne => l i.val j.val (fun e => ne (Subtype.ext e)),
    1,le_rfl,by decide,G.image (Finset.subtype pred),y⟩
  have ok : Admissible S := move t u inside (Y:=y.center) w
  have high : levels S.n ≤ levels n := Nat.succ_le_succ (Nat.log_mono_right
    (Nat.pow_le_pow_left ((Fintype.card_subtype_le pred).trans a) _))
  rw [mul_comm D]
  exact (Subsets.card_restrict inside).symm.le.trans
    ((v S ok).trans (Nat.mul_le_mul (Subsets.cost_restrict _ pred) (bound _ high)))

end
end Voronoi.Easy
