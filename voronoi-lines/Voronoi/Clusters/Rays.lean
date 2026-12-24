import Voronoi.Clusters.Charts

/-!
# Choosing compatible transverse directions by role
-/

namespace Voronoi.Clusters

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {a t : Finset S.label → ℝ}
open Breadth Paths Copies SpatialTree
open ShortPairs TwoScales
variable {D₀ : S.label → Prop} {w : Finset S.label → ℝ} {Y₀ : Finset S.label → R3}

theorem Patch.partner (b : Patch S D₀ a K η) (p : ShortPairs.Setup S a t K)
    (e : S.Hit i x y) (m : D₀ x) :
    ∃ u, S.Hit i x u ∧ D₀ u ∧ (D₀ y → u = y) ∧ ‖ray S i x u‖ = 1 := by
  have pos (u) (g : S.Hit i x u) (l : D₀ u) : ‖ray S i x u‖ = 1 :=
    ray_unit _ _ _ _ (pos_of_mul_pos_right
      ((mul_pos (p.pa i e.mem) (S.positive_d i e.mem)).trans_le (b.width g m l)) p.pos.le)
  by_cases n : D₀ y
  · exact ⟨y,e,n,fun _ => rfl,pos y e n⟩
  obtain ⟨u,h,s,r⟩ := b.mate i e.mem x e.left m
  have g : S.Hit i x u := ⟨e.mem,e.left,h,s⟩
  exact ⟨u,g,r,fun d => (n d).elim,pos u g r⟩

theorem rays (h : Guard.Bound (χ:=χ) (Charts K η δ B)) :
    Guard.Bound (χ:=χ) (fun S => ∃ D₀ a t, Patch S D₀ a K η ∧
      ShortPairs.Setup S a t K ∧ Chords.Limits (1/20) δ B S) := by
  obtain ⟨n,c,w⟩ := mesh R3 1 (by norm_num : (0:ℝ) < 1/64)
  refine h.partition (Fintype.card (Fin 4 → Fin 4 → Fin n)) ?_
  rintro S ⟨D₀,a,t,b,p,g⟩
  haveI : Nonempty S.label := Fintype.card_pos_iff.mp S.positive
  choose! u hit ok same unit using fun i x y (e : S.Hit i x y) m => b.partner p e m
  choose pick valid using S.choose_role
  let role (z : Fin 4) : Fin (S.k+2) := if h : z.val < S.k+2 then ⟨_,h⟩ else 0
  have cap : S.k+2 ≤ 4 := Nat.add_le_add_right S.small 2
  have proj (z : Fin (S.k+2)) : role (z.castLE cap) = z := by simp [role,z.isLt]
  let box (i : Finset S.label) (x y : S.label) := c (ray S i x (u i x y))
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
  refine ⟨D₀,a,t,b.sub sub,⟨p.toMeasurements.sub sub,p.big,fun _ m => p.tilt _ (sub m),
    fun _ m _ h _ z => p.normals _ (sub m) _ h _ (sub z)⟩,g.sub sub,?_⟩
  intro i j x y e f m
  have d : S.Hit i x y := ⟨sub e.mem,e.left,e.right,e.ne⟩
  have z : S.Hit j x y := ⟨sub f.mem,f.left,f.right,f.ne⟩
  have eq : box i x y = box j x y := by
    rw [← read _ _ _ d,← read _ _ _ z,(mem_fiber.mp e.mem).2,(mem_fiber.mp f.mem).2]
  have s := hit i x y d m
  have v := hit j x y z m
  exact ⟨_,_,⟨e.mem,s.left,s.right,s.ne⟩,⟨f.mem,v.left,v.right,v.ne⟩,ok _ _ _ d m,ok _ _ _ z m,
    (w _ _ (unit _ _ _ d m).le (unit _ _ _ z m).le eq).le,fun t => (same i x y d m t).symm ▸ z.right⟩

end
end Voronoi.Clusters
