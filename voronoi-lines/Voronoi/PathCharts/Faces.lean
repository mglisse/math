import Voronoi.PathCharts.Build

/-!
# Recording the comparison and direction of each chosen partner
-/

namespace Voronoi.PathCharts

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder Breadth Paths Tier Soft
open scoped Classical
noncomputable section

variable {d n m b h L J k q j : ℕ} {S : Sample R3 (some d)}
variable {A B C D G H K M R c ε η δ ξ z : ℝ} {N : R3}
variable {a t a₀ t₀ : Finset S.label → ℝ} {D₀ : S.label → Prop}
variable {p : LongStars.Setup d (1/20) R η}
variable {Φ : DiameterRows.Scheme d}

open ShortPairs

theorem faces (cfg : LongStars.Settings p B A H D ξ) (par : Soft.Parameters K B η)
    (z₀ : Soft.scale B*ξ ≤ 1) :
    Guard.Bound (χ:=some d) (PatchesIn K η B ξ) (Rate .height 1) := by
  obtain ⟨n,c,w⟩ := mesh R3 1 (by norm_num : (0:ℝ) < 1/100)
  refine BandCost.layers (price cfg par) (Rate.const (Fintype.card (Fin 4 → Fin 4 → Bool × Fin n))) ?_
  rintro S ⟨D₀,a,t,b,g⟩
  haveI : Nonempty S.label := Fintype.card_pos_iff.mp S.positive
  choose! u hit ok same unit using fun i x y (e : S.Hit i x y) m => b.partner e m
  choose pick valid using S.choose_role
  let role (z : Fin 4) : Fin (S.k+2) := if h : z.val < S.k+2 then ⟨_,h⟩ else 0
  have cap : S.k+2 ≤ 4 := Nat.add_le_add_right S.small 2
  have proj (z : Fin (S.k+2)) : role (z.castLE cap) = z := by simp [role,z.isLt]
  let box (i : Finset S.label) (x y : S.label) :=
    (decide (Steady S a K i x (u i x y)),c (ray S i (u i x y) x))
  let record (i : Finset S.label) := fun x y => box i (pick (role x) i) (pick (role y) i)
  have read (i x y) (e : S.Hit i x y) :
      record i ((S.color x).castLE cap) ((S.color y).castLE cap) = box i x y := by
    unfold record
    rw [proj,proj]
    exact congrArg₂ (box i) (S.s.inj i e.mem (valid _ i e.mem).1 e.left (valid _ i e.mem).2)
      (S.s.inj i e.mem (valid _ i e.mem).1 e.right (valid _ i e.mem).2)
  refine ⟨_,record,card_le_univ _,?_⟩
  intro l _
  have sub : (S.piece record l).M ⊆ S.M := fun _ h => (mem_fiber.mp h).1
  apply build cfg par z₀ b g sub
  intro i j x y e f m
  have d : S.Hit i x y := ⟨sub e.mem,e.left,e.right,e.ne⟩
  have z : S.Hit j x y := ⟨sub f.mem,f.left,f.right,f.ne⟩
  have eq : box i x y = box j x y := by
    rw [← read _ _ _ d,← read _ _ _ z,(mem_fiber.mp e.mem).2,(mem_fiber.mp f.mem).2]
  have s := hit i x y d m
  have v := hit j x y z m
  have stable : Steady S a K i x (u i x y) ↔ Steady S a K j x (u j x y) := by
    simpa only [box,decide_eq_decide] using congrArg Prod.fst eq
  exact ⟨_,_,⟨e.mem,s.left,s.right,s.ne⟩,⟨f.mem,v.left,v.right,v.ne⟩,ok _ _ _ d m,ok _ _ _ z m,
    stable,(w _ _ (unit _ _ _ d m) (unit _ _ _ z m) (congrArg Prod.snd eq)).le,
    fun t => (same i x y d m t).trans (same j x y z m t).symm⟩

end
end Voronoi.PathCharts
