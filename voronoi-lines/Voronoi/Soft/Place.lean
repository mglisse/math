import Voronoi.Soft.Ready

/-!
# Following each short cluster on the spatial tree
-/

namespace Voronoi.Soft

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {a t : Finset S.label → ℝ}
open Breadth Paths Copies SpatialTree
open ShortPairs
variable {w : Finset S.label → ℝ}
variable {D₀ : S.label → Prop}

theorem Patch.tree (p : Patch S D₀ a K η B) (k : 1 ≤ K) :
    ∃ (X₀ : Finset R3) (f : SpatialTree.Levels X₀) (p q : ↥S.M → Node f),
      ∀ i, Clusters.Segment S D₀ (factor K) i.val (p i) (q i) := by
  choose Z d b using fun i : ↥S.M => p.anchor i.val i.property
  obtain ⟨u,v,pu,lo,hi⟩ := Clusters.bounds (fun i => d i / 2) (fun i : ↥S.M => S.d i.val)
    (fun i => half_pos (b i).pos)
  obtain ⟨D,s⟩ := Spatial.packing R3 8
  obtain ⟨f,z,w⟩ := SpatialTree.levels (univ.image Z) s pu v
  choose l r t using fun i : ↥S.M => (b i).segment (f:=f) (factor_big k) i.property
    (mem_image_of_mem Z (mem_univ i)) (z.trans (lo i)) ((hi i).trans w)
  exact ⟨_,f,l,r,t⟩

variable {X₀ : Finset R3} {f : SpatialTree.Levels X₀} {p q₀ Z₀ : Node f}

theorem Chart.radius (b : Chart S D₀ a t K η δ B)
    (b₀ : Parameters K B η) {p' q' : Node f} (g : Clusters.Segment S D₀ (factor K) i p q₀) (h : Clusters.Segment S D₀ (factor K) j p' q')
    (l : p ≤ Z₀) (r : Z₀ ≤ q₀) (l' : p' ≤ Z₀) (r' : Z₀ ≤ q')
    (e : S.Hit i x y) (d : S.Hit j x y) (m : D₀ x) : S.r j ≤ 64*S.r i := by
  obtain ⟨u,v,s,w,mu,mv,agree,facing,shared⟩ := b.faces e d m
  have k := b.setup.big
  obtain ⟨si,near⟩ := g.near (factor_big k) r s m mu
  obtain ⟨sj,next⟩ := h.near (factor_big k) r' w m mv
  have shift : ‖S.Q i x-S.Q j x‖ ≤ Clusters.allowance (factor K) Z₀.radius := by
    rw [← dist_eq_norm]
    rw [dist_comm] at next
    linarith only [dist_triangle (S.Q i x) Z₀.center (S.Q j x),near,next]
  by_cases z : Steady S a K i x u
  case neg =>
    obtain ⟨T,opp,low,_⟩ := b.opposite b₀ s m mu ((b.pair s m mu).resolve_left z)
    refine (opp.radius b.setup.toMeasurements d.mem d.left
      (b.setup.normals i e.mem x e.left j d.mem x d.left)
      (Opposite.Test.reach si shift ?_) ?_).le
    · apply le_of_mul_le_mul_left _ (one_pos.trans_le (factor_big k))
      linarith only [g.large l,low,S.positive_d _ e.mem]
    have v := le_mul_of_one_le_left ((norm_nonneg _).trans shift) (factor_big k)
    linarith only [g.large l,v,shift,S.positive_d _ e.mem]
  have meet : Meet S a K (Clusters.allowance (factor K) Z₀.radius) i j x u v := by
    refine ⟨b.chord b₀.pb s z,b.chord b₀.pb w (agree.mp z),si,sj,shift,?_,?_,
      b.setup.normals i e.mem x e.left j d.mem x d.left,?_⟩
    · have h₀ := g.large l
      unfold factor at *
      linarith only [h₀,S.positive_d _ e.mem]
    · have h₀ := h.large l'
      unfold factor at *
      linarith only [h₀,S.positive_d _ d.mem]
    rw [axis,axis,neg_sub_neg,norm_sub_rev]
    exact facing
  by_cases n : D₀ y
  · have eq := shared n
    subst v
    exact (meet.radius_short b.setup.toMeasurements).le
  have t : ¬(D₀ x ∧ D₀ y) := fun h => n h.2
  exact (meet.radius_long b.setup.toMeasurements e d (b.sep e t) (b.sep d t)).le

theorem Chart.placed (b : Chart S D₀ a t K η δ B) (b₀ : Parameters K B η) :
    TwoScales.Placed S (Clusters.cost (factor K)) (fun x y => D₀ x ∧ D₀ y) := by
  obtain ⟨X₀,f,p,q,h⟩ := b.tree b.setup.big
  refine ⟨X₀,f,p,q,fun i => (h i).low,?_,?_,?_⟩
  · intro i j e n m Z l r u v
    obtain ⟨x,y,d⟩ := mem_two.mp n
    obtain ⟨x',y',_⟩ := mem_two.mp m
    have s : S.Hit i.val e.1 e.2 := ⟨i.property,x,y,ne_of_lt d⟩
    have z : S.Hit j.val e.1 e.2 := ⟨j.property,x',y',ne_of_lt d⟩
    rcases b.one s with w|w
    · exact b.radius b₀ (h i) (h j) l r u v s z w
    exact b.radius b₀ (h i) (h j) l r u v s.symm z.symm w
  · exact fun i _ _ e l => ⟨_,(h i).low,le_rfl,((h i).bottom e l.1 l.2).1⟩
  exact fun i _ _ e _ => ⟨_,le_rfl,(h i).low,(h i).high e⟩

def Charts (K η δ B : ℝ) (S : Sample R3 χ) := ∃ D₀ a t, Chart S D₀ a t K η δ B

theorem charts {j₀ : ℕ} (V : Motion χ)
    (pv : ∀ b, Agreement.Bound j₀ (V.price b)) (pz : Agreement.Bound j₀ P.labels) (d : Chords.Parameters P (1/20) B A J R)
    (b : Parameters K B η) :
    Guard.Bound (χ:=χ) (Charts K η (P.atQ 0).δ B) (Agreement.Bound j₀) := by
  refine model_count V pv pz d (Clusters.cost_big (factor_big b.pk)) b.pe b.le (K:=1000000000000*K) ?_
  rintro S ⟨D₀,a,t,p⟩ U sub
  have g := p.sub sub
  refine ⟨fun x y => D₀ x ∧ D₀ y,g.limits,g.placed b,?_,fun _ _ _ e => g.outer b d.room e⟩
  intro β inst π₀ name R m n₀ steps enough
  exact Opposite.short_test g.setup steps (fun _ _ _ e => g.inner b e) enough

end
end Voronoi.Soft
