import Voronoi.Needle.Transfer
import Voronoi.Shadow.Double
import Voronoi.Subsets.Record

/-!
# From colored triples to tested triples on the original labels

A tested triple carries three of the four original colors.
Restrict to the labels of those colors before renumbering.
No new test or geometric perturbation is needed for this step.
-/

namespace Voronoi.Needle

open Finset Exponent Exponent.Count Nearest Budget Orders Shadow
open scoped Classical
noncomputable section

variable {α : Type} [Fintype α] [LinearOrder α] {L : α → Site R3} {M G : Finset (Finset α)}
variable {X : Finset α → R3} {c : α → Fin 4} {F : Finset (Fin 4)}

theorem checks (h : Triangle L M X c) (u : G ⊆ M) :
    Recorded (k:=2) Germ.limit L G X c := by
  refine ⟨fun _ a => h.sep _ (u a),fun _ a _ b => h.once _ (u a) _ (u b),?_⟩
  intro V
  obtain ⟨Z,m,g⟩ := h.tests V
  refine ⟨Z,m,?_⟩
  intro W w out i a j b ne p q colors
  obtain ⟨v,t,f⟩ := g W (u w) out i a j b ne p q colors
  refine ⟨v,t,?_⟩
  intro k mk ki kj eq
  apply f k _ ki kj
  exact mem_inter.mpr ⟨mk,(exact_winners _ _ k).mpr fun l =>
    (h.weak W (u w) _ a l).trans_eq eq.symm⟩

theorem tested_of_price {f : ℕ → ℕ} {n D d : ℕ}
    (v : Guard.Pays (χ:=some Germ.limit) Three f)
    (bound : ∀ h, h ≤ levels n → f h ≤ D) (pay : 16*D ≤ d) : TripleCost n d := by
  intro α _ _ _ a L d M X c h
  let G (F : Finset (Fin 4)) := M.filter fun i => i.image c = F
  have cov : M ⊆ univ.biUnion G :=
    fun i m => mem_biUnion.mpr ⟨i.image c,mem_univ _,mem_filter.mpr ⟨m,rfl⟩⟩
  have bill (F) : (G F).card ≤ (support M).card * D := by
    rcases (G F).eq_empty_or_nonempty with z|⟨J,t⟩
    · simp [z]
    have u : G F ⊆ M := filter_subset _ _
    have keep : ∀ i ∈ G F, i.image c = F := fun _ m => (mem_filter.mp m).2
    have size : F.card = 1+2 := by
      rw [← keep J t,card_image_of_injOn (h.colors J (u t)),h.size J (u t)]
    obtain ⟨s,_⟩ := Subsets.restrict_colors (checks h u) (fun _ m => h.weak _ (u m))
      (fun _ m => h.colors _ (u m)) keep size
    let pred := fun x => c x ∈ F
    have keep' (i) (m : i ∈ G F) (x) (l : x ∈ i) : pred x := by
      change c x ∈ F
      rw [← keep i m]
      exact mem_image_of_mem _ l
    have pos : 1 ≤ Fintype.card (Subtype pred) := by
      obtain ⟨x,hx⟩ := card_pos.mp (by rw [h.size _ (u t)]; decide : 0 < J.card)
      exact Fintype.card_pos_iff.mpr ⟨⟨x,keep' J t x hx⟩⟩
    let S : Sample R3 (some Germ.limit) := ⟨Subtype pred,pos,fun x => L x.val,
      fun i j ne => d i.val j.val (fun e => ne (Subtype.ext e)),
      1,le_rfl,by decide,(G F).image (Finset.subtype pred),s⟩
    have high : levels S.n ≤ levels n := Nat.succ_le_succ (Nat.log_mono_right
      (Nat.pow_le_pow_left ((Fintype.card_subtype_le pred).trans a) _))
    have low := bound _ high
    exact (Subsets.card_restrict keep').symm.le.trans
      ((v S (fun _ m => s.size _ m)).trans (Nat.mul_le_mul
        ((Subsets.cost_restrict _ pred).trans (card_le_card (support_mono u))) low))
  apply (card_le_card cov).trans
  refine (Storage.union_card_le univ G (fun F _ => bill F)).trans ?_
  rw [show (univ : Finset (Finset (Fin 4))).card = 16 by simp,← mul_assoc,mul_right_comm]
  exact Nat.mul_le_mul_right _ pay

theorem tested (g : Guard.Bound (χ:=some Germ.limit) Three) : TripleEstimate := by
  obtain ⟨f,y,v⟩ := g
  obtain ⟨k,b⟩ := y.bound
  obtain ⟨j,r⟩ := ((Repetition.Small.const 16).mul
    ((Repetition.Small.log.add (Repetition.Small.const 2)).pow k)).bound
  refine ⟨j,fun n _ => tested_of_price (f:=f) v ?_ (r (levels n))⟩
  intro h high
  exact (b h).trans (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.log_mono_right high) _) _)

end
end Voronoi.Needle
