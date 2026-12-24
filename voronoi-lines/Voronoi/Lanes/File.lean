import Voronoi.Lanes.Joint

/-!
# A list of cells with a direction from each higher start
-/

namespace Voronoi.Lanes

open Finset Timeline Tickets Branches
open scoped Classical
noncomputable section

variable {α β γ δ ι κ τ ν : Type}
variable {I J : Finset ι} {i j u v : ι}
variable {p q : ι → γ} {e : ι → α × α} {k : ι → κ}
variable {x y : ι → τ} {w w' : γ → τ}
variable {b n D K L h m F : ℕ}

variable [LinearOrder τ] {A B : Finset ((α × α) × γ)} {out out' : τ → α → Finset α}

variable [PartialOrder γ]

/-- At each mark the selected point is either on the actual path
or serves it from a higher point. In the latter case we retain
the traversal giving the direction. -/
structure File (I : Finset ι) (p q : ι → γ) (e : ι → α × α) (w w' : γ → τ) (n D : ℕ) where
  cell : ι → γ
  out : τ → α → Finset α
  other : τ → α → Finset α
  size : units I e cell ≤ n
  left : ∀ t x, (out t x).card ≤ D
  right : ∀ t x, (other t x).card ≤ D
  law : ∀ ⦃i⦄, i ∈ I → (p i ≤ cell i ∧ cell i ≤ q i) ∨
    (cell i ≤ p i ∧ (Send out (w (cell i)) (w (cell i)) (w (q i)) (e i) ∨
      Send other (w' (cell i)) (w' (cell i)) (w' (q i)) (e i)))

theorem chosen [Nonempty γ] (a : ListAt I p q e w w' A out out') (size : A.card ≤ n)
    (l : ∀ t x, (out t x).card ≤ D) (r : ∀ t x, (out' t x).card ≤ D) :
    Nonempty (File I p q e w w' n D) := by
  unfold ListAt at a
  choose! c h z using a
  have sub : I.image (fun i => (e i,c i)) ⊆ A := by
    intro x m
    obtain ⟨i,u,rfl⟩ := mem_image.mp m
    exact h i u
  exact ⟨⟨c,out,out',(card_le_card sub).trans size,l,r,fun _ m => z _ m⟩⟩

def toll (b h F : ℕ) := (Tickets.toll b h * 4) * (2*(F+1))

theorem toll_small (b F : ℕ) : Repetition.Small (fun h => toll b h F) :=
  ((Tickets.toll_small b).mul (.const _)).mul (.const _)

variable [Fintype γ] [Nonempty γ] [Fintype α]

theorem file (tree : Tree γ F) (ord : Walks w w') (size : I.card ≤ 2^h) (big : 2 ≤ b)
    (low : ∀ i ∈ I, p i ≤ q i) (list₀ : units I e k ≤ K)
    (left : RunsOf I (w ∘ q) e k) (right : RunsOf I (w' ∘ q) e k)
    (l : Test I (w ∘ p) (w ∘ q) e k b D) (r : Test I (w' ∘ p) (w' ∘ q) e k b D) :
    Nonempty (File I p q e w w' (K * toll b h F) (load b h D)) := by
  obtain ⟨A,u,s,a,x⟩ := prepare size big (fun i m => ord.left.mono (low i m)) list₀ left l
  obtain ⟨B,v,t,d,y⟩ := prepare size big (fun i m => ord.right.mono (low i m)) list₀ right r
  obtain ⟨H,z,g⟩ := together tree ord low x y
  exact chosen g (z.trans ((Nat.mul_le_mul_right _ (Nat.add_le_add s t)).trans_eq
    (by unfold toll; ring))) a d

end
end Voronoi.Lanes
