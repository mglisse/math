import Voronoi.Falling.Shift

/-!
# The outer position order and the inner radius order
-/

namespace Voronoi.Falling

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z z' x' y' : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {a t h w p g : Finset S.label → ℝ}
variable {f : ℕ → ℕ} {root : Finset S.label → Finset S.label}
open Breadth Paths
variable {tag : Keys S n} {axis : Fin n → R3}

abbrev tags (n : ℕ) := Fintype.card (Fin n × Bool)

namespace Borrow
variable (b : Borrow S c ε η J h w p)
include b

theorem blocks (V : Motion χ) (q : ℕ) (d : Run (χ:=χ) c ε η J (tags n) m f) (col : Coloring (χ:=χ) ε n)
    (g : Spacing 2 ε M) (size : ∀ i ∈ S.M, ∀ x ∈ i, ‖S.Q i x‖ ≤ 201*w i)
    (A : Series S w (steps V m) M) :
    Sparse univ A.record q (price V f (levels S.n)) := by
  obtain ⟨l,a,o⟩ := b.make col
  have t := Scales.fine b.setup
  refine breakup V q t.pe (t.ec.trans t.cap) g.big g.jump (fun _ m => b.pos m) size
    (Pinned S w ε) ?_ ?_ A
  · intro s i x y z k hit hz h small earlier low
    have r := b.pos earlier.mem
    refine ⟨hit,hz,by linarith only [h,low,r],?_,small⟩
    intro u v
    exact ((S.L u).sizes (S.X k)).1.trans
      (by change ‖S.Q k u‖ ≤ s; linarith only [size _ earlier.mem _ (earlier.mem_of v),low,r])
  intro s U F sub gap cover
  refine d q S h w p l a s F o U sub ?_ cover
  intro i j lt x hx y hy
  have r := b.pos (sub i hx)
  have e := (mul_le_mul_of_nonneg_right g.high r.le).trans (gap lt x hx y hy).le
  exact ⟨.inl e,by linarith only [e,r]⟩

theorem radius (d : Run (χ:=χ) c ε η J (tags n) m f) (col : Coloring (χ:=χ) ε n)
    (band : ∀ i ∈ S.M, w i ∈ Set.Icc B (2*B))
    (size : ∀ i ∈ S.M, ∀ x ∈ i, ‖S.Q i x‖ ≤ (ε/100000)*B) :
    Ribbon.Schedule S (m+1) (Orders.density (f (levels S.n))) := by
  obtain ⟨l,a,o⟩ := b.make col
  let r := Timeline.index (S.M.image (Guard.band S)) ∘ Guard.band S
  have g := Timeline.index_strict (S.M.image (Guard.band S))
  refine ⟨r,fun _ l _ a => g.injOn (mem_image_of_mem _ l) (mem_image_of_mem _ a),
    Orders.scalar S.rank_size ?_⟩
  intro t
  let U := fun k => S.M.filter fun i => r i ∈ t.piece k
  refine d _ S h w p l a ((ε/100000)*B) _ o U (fun _ => filter_subset _ _) ?_ ?_
  · intro j k e i hi l hl
    obtain ⟨mi,x⟩ := mem_filter.mp hi
    obtain ⟨ml,y⟩ := mem_filter.mp hl
    exact ⟨.inr ((g.lt_iff_lt (mem_image_of_mem _ mi)
      (mem_image_of_mem _ ml)).mp (t.apart e _ x _ y)),
      by linarith only [(band _ mi).2,(band _ ml).1]⟩
  intro x y g k
  obtain ⟨i,l,a⟩ := g k
  have hit : S.Hit i x y := Sample.hit l
  have mi := hit.mem
  refine ⟨i,mem_filter.mpr ⟨mi,a⟩,x,hit,.inl rfl,size _ mi _ hit.left,?_,
    mul_le_mul_of_nonneg_left (band _ mi).1 (Scales.fine b.setup).pe.le⟩
  intro z hz
  exact ((S.L z).sizes (S.X i)).1.trans (size _ mi _ (hit.mem_of hz))

theorem translated (d : Run (χ:=χ) c ε η J (tags n) m f) (col : Coloring (χ:=χ) ε n)
    (band : ∀ i ∈ S.M, w i ∈ Set.Icc B (2*B))
    (size : ∀ i ∈ S.M, ∀ x ∈ i, dist (S.Q i x) O ≤ (ε/100000)*B) :
    Ribbon.Schedule S (m+1) (Orders.density (f (levels S.n))) := by
  obtain ⟨z,g,l⟩ := (b.shift O).radius d col band
    (fun i a x k => by rw [Bundle.translated_foot,← dist_eq_norm]; exact size _ a _ k)
  have e (i) : Guard.band (S.inUnits O one_pos) i = Guard.band S i :=
    congrArg Dyadic.idx (div_one (S.r i))
  refine ⟨z,?_,l⟩
  intro i v j a k
  exact (e i).symm.trans ((g i v j a k).trans (e j))

end Borrow

def Borrowers (c ε η J : ℝ) (S : Sample R3 χ) := ∃ h w p, Borrow S c ε η J h w p

theorem borrowers (V : Motion χ) (P : Angles χ) (b : Setup c ε η J) (e : 100*c ≤ (P.atQ 0).δ) :
    Guard.Bound (χ:=χ) (Borrowers c ε η J) := by
  obtain ⟨n,col⟩ := coloring (χ:=χ) b.pe
  obtain ⟨m,f,s,d⟩ := Scales.run P b.pos e ε η J (tags n)
  obtain ⟨M,u⟩ := spacing 2 b.pe
  obtain ⟨l,cut⟩ := smaller_balls R3 (Scales.fine b)
  refine Ribbon.spatial_radius R3 V (a:=steps V (many m)) (b:=many m+1) (m:=l) (R:=M)
    (price_slow V (fee_slow m s)) (fee_slow m s).density ?_
  rintro S ⟨h,w,p,v⟩
  have gauge : Gauge S id w :=
    ⟨fun _ h => v.pos h,(ordinary S).expand,(ordinary S).along,
      fun _ h _ x _ y => ((ordinary S).spread _ h _ x _ y).trans (v.lower _ h)⟩
  refine ⟨id,w,⟨gauge,?_,fun _ _ _ _ _ _ _ _ => represents trivial⟩,?_⟩
  · intro i _ x _ I sub fit A
    refine ((v.shift (S.Q i x)).sub sub).blocks V _ (run d) col u ?_ A
    intro j hj y hy
    change ‖(S.inUnits (S.Q i x) one_pos).Q j y‖ ≤ _
    rw [Bundle.translated_foot,← dist_eq_norm]
    exact fit _ hj _ hy
  intro F sub Z band fit
  refine cut (S.within F sub) w id Z (ordinary _) (fun _ m => v.short _ (sub m)) band fit ?_
  intro I a O B _ l near
  exact ((v.sub sub).sub a).translated (O:=O) (run d) col l near

end
end Voronoi.Falling
