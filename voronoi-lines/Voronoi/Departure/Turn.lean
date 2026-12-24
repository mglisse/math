import Voronoi.Departure.Book

/-!
# Restricting the list and reversing the axis of travel
-/

namespace Voronoi.Departure

open Finset Exponent Axial Reach
open scoped Classical
noncomputable section

variable {ι : Type} {a b c d i j h l y z : ι} {V : Finset ι} {E : Finset (ι × ι)}
variable {f : Frame R3} {L : ι → Site R3} {Z : ι → R3} {G F : ι → ι → Prop}
variable {n m q k p D : ℕ} {l₀ z₀ : Fin n → ℝ} {e : Fin m ↪o Fin n}
variable {P Q : Fin n → Prop} {s t x r w A H K ε δ : ℝ} {X Y O : R3}

open Book
variable {B : Book ι n} {u v o : Fin n} {U : ι → ι → ℝ}

theorem same_rev (i : Site R3) : i.Same i.rev := ⟨rfl,.inr rfl⟩

namespace Book

variable {v : Fin m}

theorem order_turn (B : Book ι n) (k : Fin n) (i : ι) :
    B.turn.order k i = - B.order k i :=
  view_flip B.f (4*B.lo k) (B.L i).u

theorem len_flip (B : Book ι n) (i j : ι) : B.len j i = B.len i j := dist_comm _ _

theorem Valid.turn (g : B.Valid) : B.turn.Valid := by
  refine ⟨g.spans,g.top,fun i a => ((same_rev _).foot _).trans (g.base a),
    fun _ _ e => congrArg Site.rev (g.same e),?_,g.pos,g.small,?_,?_,g.room,g.growth,?_,?_⟩
  · intro i j mi mj ne e
    exact g.dir mi mj ne (neg_injective e)
  · intro i mi
    change ‖-(B.L i).u - -B.f.e‖ ≤ B.η
    rw [neg_sub_neg,norm_sub_rev]
    exact g.cap mi
  · intro k i mi
    exact ((same_rev _).angle _).trans_le (g.tilt k mi)
  · intro u t ht
    obtain ⟨p,q,z⟩ := g.allow u t ht
    refine ⟨p,q,?_⟩
    intro i mi
    change |inner ℝ (B.L i).rev.u B.f.N| * B.gain t ≤ _
    rw [(same_rev _).angle]
    exact z mi
  · intro t
    rcases g.flat t with v|v
    · exact .inl v
    refine .inr ?_
    intro i j mi mj
    change B.len i j ≤ 2*‖offset (B.L i).rev (B.L j).rev (B.Z i)‖
    rw [offset,(same_rev _).foot,(same_rev _).foot]
    exact v mi mj

theorem Contact.turn (g : B.Contact u i X w t x r) : B.turn.Contact u i X w t (-x) r := by
  refine ⟨⟨g.ray.pr,by rw [abs_neg]; exact g.ray.narrow,?_⟩,by rw [abs_neg]; exact g.narrow,
    g.lower,g.upper,g.scale,?_⟩
  · change (B.L i).rev.residual X = r • B.f.flip.V t (-x)
    rw [Site.residual,(same_rev _).foot,← Site.residual,g.ray.eq]
    simp only [Frame.V,Frame.flip,neg_smul,smul_neg,neg_neg]
  · change ‖(B.L i).rev.foot X - B.Z i‖ ≤ _
    rw [(same_rev _).foot]
    exact g.travel

theorem Visit.turn (g : B.Visit u i j) : B.turn.Visit u j i := by
  obtain ⟨t,x,r,v⟩ := g.left
  obtain ⟨s,y,z,h⟩ := g.right
  refine ⟨g.pos,(B.len_flip i j).symm ▸ g.size,⟨_,_,_,h.turn⟩,⟨_,_,_,v.turn⟩,?_,?_,?_⟩
  · dsimp only [Book.turn,Function.comp_apply]
    rw [(same_rev _).foot,(same_rev _).foot,norm_sub_rev]
    exact g.chord
  · dsimp only [Book.turn,Function.comp_apply]
    rw [(same_rev _).score,(same_rev _).score,g.tie]
  · intro a m l r
    dsimp only [Book.turn,Function.comp_apply]
    rw [(same_rev _).score,(same_rev _).score,g.tie]
    exact g.strict m r l

theorem Edge.turn (g : B.Edge i j) : B.turn.Edge j i :=
  ⟨g.last,g.first,(B.len_flip i j).symm ▸ g.pos,B.route.flip g.allowed,fun _ => (g.visit _).turn⟩

theorem Up.turn (g : B.Up i j) : B.turn.Up j i :=
  ⟨g.toEdge.turn,fun k => by rw [order_turn,order_turn]; exact neg_le_neg (g.le _)⟩

theorem Valid.sub (g : B.Valid) (e : Fin m ↪o Fin n) : (B.sub e).Valid :=
  ⟨⟨fun _ => g.spans.pos _,fun _ => g.spans.size _,fun _ => g.spans.wide _,
    fun _ => g.spans.margin _,fun _ _ lt => g.spans.gap (e.strictMono lt)⟩,
    fun _ => g.top _,g.base,g.same,g.dir,g.pos,g.small,g.cap,fun _ => g.tilt _,
    fun _ => g.room _,g.growth,fun _ => g.allow _,g.flat⟩

theorem Contact.sub (g : B.Contact (e v) i X w t x r) :
    (B.sub e).Contact v i X w t x r :=
  ⟨g.ray,g.narrow,g.lower,g.upper,g.scale,g.travel⟩

theorem Visit.sub (g : B.Visit (e v) i j) : (B.sub e).Visit v i j := by
  obtain ⟨_,_,_,a⟩ := g.left
  obtain ⟨_,_,_,b⟩ := g.right
  exact ⟨g.pos,g.size,⟨_,_,_,a.sub⟩,⟨_,_,_,b.sub⟩,g.chord,g.tie,g.strict⟩

theorem Edge.sub (g : B.Edge i j) (e : Fin m ↪o Fin n) : (B.sub e).Edge i j :=
  ⟨g.first,g.last,g.pos,g.allowed,fun _ => (g.visit _).sub⟩

theorem Up.sub (g : B.Up i j) (e : Fin m ↪o Fin n) : (B.sub e).Up i j :=
  ⟨g.toEdge.sub e,fun _ => g.le _⟩

end Book

end
end Voronoi.Departure
