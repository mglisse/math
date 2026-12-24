import Voronoi.Branches.Access
import Voronoi.Branches.Junction

/-!
# The two traversals give one table of outgoing neighbors
-/

namespace Voronoi.Branches

open Finset Exponent Exponent.Count Rounding
open scoped Classical
noncomputable section

variable {α ι β γ δ : Type} [Fintype α] [LinearOrder α] [Fintype ι]
variable [Fintype γ] [PartialOrder γ] [LinearOrder δ]
variable {p q : ι → γ} {g : ι → Finset α} {i j t u : ι}
variable {S T : Finset α} {x y : α} {e : α × α} {U V : Finset ι}
variable {a b c d r s : γ} {w v : γ → δ} {A B : Finset γ}
variable {C D F G K L M n m h k : ℕ}

def runs (m h D : ℕ) := 4 * Rounding.scale (Short.price (2*m) h * D)

def cost (m h : ℕ) := 16 * (4 * (Short.price (2*m) h + 1))

omit [Fintype γ] in
theorem prepare (o : Traversal w) (low : ∀ i, p i ≤ q i) (size : ∀ i, (g i).card ≤ 4)
    (pos : 0 < (support (univ.image g)).card) (sm : Fintype.card ι ≤ 2^h)
    (test : Steps g p q w m D) :
    ∃ H out, Reader g p q w H out ∧
      (∑ e, (H e).card) ≤ cost m h * (support (univ.image g)).card ∧
      ∀ a x, (out a x).card ≤ runs m h D := by
  obtain ⟨ord,l,t⟩ := arrange p q w fun i => o.mono (low i)
  obtain ⟨B,hits⟩ := Spans.visits g t.low
  obtain ⟨f⟩ := flow (hits.budget (t.outer test) sm) (hits.small size) (by positivity)
  refine ⟨_,_,read t f hits,?_,table_size _ _ _⟩
  exact (sum_le_sum (fun _ _ => card_image_le)).trans
    ((Spans.points_size f).trans_eq (by unfold cost; ring))

variable {H G₁ G₂ : α × α → Finset γ} {out O₁ O₂ : γ → α → Finset α}

/-- Points on the path or an outgoing arc that can be used along
the whole path, starting at an ancestor of its top. -/
def Service (g : ι → Finset α) (p q : ι → γ)
    (H : α × α → Finset γ) (out : γ → α → Finset α) :=
  ∀ ⦃i e⦄, e ∈ two (g i) →
    (∃ d ∈ H e, p i ≤ d ∧ d ≤ q i) ∨
    (∃ d ∈ H e, d ≤ p i ∧ ∃ x y, (e = (x,y) ∨ e = (y,x)) ∧
      ∀ z, d ≤ z → z ≤ q i → y ∈ out z x)

def both (O₁ O₂ : γ → α → Finset α) (z : γ) (x : α) := O₁ z x ∪ O₂ z x

omit [Fintype γ] [Fintype ι] [Fintype α] in
theorem join (o : Walks w v) (low : ∀ i, p i ≤ q i)
    (f : Reader g p q w G₁ O₁) (f' : Reader g p q v G₂ O₂)
    (key : ∀ e, ∀ a ∈ G₁ e ∪ G₂ e, ∀ b ∈ G₁ e ∪ G₂ e, ∀ r s, r ≤ s →
      ∀ {w v : γ → δ}, Walks w v → w a ≤ w s → v b ≤ v s →
        (∃ d ∈ H e, r ≤ d ∧ d ≤ s) ∨
        (∃ c ∈ H e, c ≤ r ∧ (w a < w c ∨ v b < v c))) :
    Service g p q H (both O₁ O₂) := by
  intro i e m
  obtain ⟨a,ma,u,x⟩ := f m
  obtain ⟨b,mb,l,y⟩ := f' m
  rcases key e a (mem_union_left _ ma) b (mem_union_right _ mb) _ _ (low i) o u l with
    d|⟨c,mc,h,r|r⟩
  · exact .inl d
  · obtain ⟨s,t,pay,k⟩ := x (r.trans_le (o.left.mono h))
    exact .inr ⟨c,mc,h,s,t,pay,fun z a b =>
      mem_union_left _ (k z (r.trans_le (o.left.mono a)) (o.left.mono b))⟩
  obtain ⟨s,t,pay,k⟩ := y (r.trans_le (o.right.mono h))
  exact .inr ⟨c,mc,h,s,t,pay,fun z a b =>
    mem_union_right _ (k z (r.trans_le (o.right.mono a)) (o.right.mono b))⟩

def locations (m h F : ℕ) := (cost m h + cost m h) * (2*(F+1))

theorem service (τ : Tree γ F) (o : Walks w v) (low : ∀ i, p i ≤ q i)
    (size : ∀ i, (g i).card ≤ 4) (pos : 0 < (support (univ.image g)).card)
    (sm : Fintype.card ι ≤ 2^h) (l : Steps g p q w m D) (r : Steps g p q v m D) :
    ∃ H out, Service g p q H out ∧
      (∑ e, (H e).card) ≤ locations m h F * (support (univ.image g)).card ∧
      ∀ a x, (out a x).card ≤ 2*runs m h D := by
  obtain ⟨G₁,O₁,f,n,b⟩ := prepare o.left low size pos sm l
  obtain ⟨G₂,O₂,f',n',b'⟩ := prepare o.right low size pos sm r
  choose H len key using fun e => junctions (δ:=δ) τ (G₁ e ∪ G₂ e)
  refine ⟨H,_,join o low f f' key,(sum_le_sum (fun e _ => len e)).trans ?_,fun a x => ?_⟩
  · rw [← sum_mul]
    refine (Nat.mul_le_mul_right _ (sum_le_sum fun e _ => card_union_le (G₁ e) (G₂ e))).trans ?_
    rw [sum_add_distrib]
    exact (Nat.mul_le_mul_right _ (Nat.add_le_add n n')).trans_eq (by unfold locations; ring)
  exact (card_union_le _ _).trans ((Nat.add_le_add (b a x) (b' a x)).trans_eq (two_mul _).symm)

end
end Voronoi.Branches
