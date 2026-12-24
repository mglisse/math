import Voronoi.Road.Length

/-!
# A direct travel test at a specified depth
-/

namespace Voronoi.Road

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j : Finset S.label} {N O Z X Y U : R3} {c δ ε η J L R K T D : ℝ}
variable {b n m q k h : ℕ} {P : Angles χ} {f g x y : ℕ → ℕ} {V : ℕ → Motion χ}
open Breadth Travel
open Synchrony

theorem direct (V : Motion χ) (pack : Spatial.Packing ℝ 10000 n) (p : Net b) (j₀ : ℕ) :
    Direct (χ:=χ) (length (required V n) j₀) (price V b (required V n) j₀) := by
  let m := required V n
  let l := 2*(Agreement.need (j₀+1) m)+1
  have move₀ := move V pack
  rintro q S U F ⟨cap,A,σ,sep,ok⟩
  refine Sample.by_roles (S:=S) ?_ ?_
  · intro x y g
    obtain ⟨_,_,h⟩ := ok _ _ g ⟨0,Nat.succ_pos _⟩
    exact h.ne_color
  intro c d diff
  let step := fun (k : Bool → Bool) t x y =>
    ∃ i ∈ A t, S.Hit i x y ∧ σ i x = k false ∧ σ i y = k true
  refine Sparse.steps step (Nat.lt_succ_self (Fintype.card (Bool → Bool)*l)) ?_ ?_
  · intro x y g t
    obtain ⟨i,u,h⟩ := ok _ _ g.2.2 t
    exact ⟨fun z => if z then σ i y else σ i x,i,u,h,rfl,rfl⟩
  intro k r
  let G := fun x y => S.RolesAt c d F x y ∧ ∀ t, step k (r t) x y
  choose i u h a z using fun t (e : Edges G) => e.property.2 t
  have side : SameSide G := by
    intro x e f v w
    let j (e : Edges G) : Edges (S.RolesAt c d F) := ⟨e.val,e.property.1⟩
    exact sameSide diff F (e:=j e) (f:=j f) v w
  have h₀ : SetUp S k G i (fun t e => S.d (i t e)) := by
    refine ⟨side,h,fun _ _ => S.positive_d _ (h _ _).mem,?_,?_⟩
    · exact fun t e b c => Aspect.span (h t e).mem ((h t e).mem_of (on_edge e c))
        ((h t e).mem_of (on_edge e b))
    intro t l lt e f b hit
    have d := sep (r.strictMono lt) _ (u _ e) _ (u _ f) _ ((h _ _).mem_of (on_edge e b))
      ((h _ _).mem_of hit)
    have eq : σ (i t e) (label e b) = k b := by cases b <;> [exact a t e; exact z t e]
    rw [eq] at d
    exact d
  exact synchronize (j₀:=j₀) cap p h₀ (fun G => move₀ q S G U k)

end
end Voronoi.Road
