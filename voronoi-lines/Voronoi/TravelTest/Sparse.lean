import Voronoi.TravelTest.Direction

/-!
# The two roles either travel together or apart
-/

namespace Voronoi.TravelTest

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder Breadth Travel Synchrony
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {S : Sample R3 χ} {F : S.label → S.label → Prop}
variable {U : R3} {b n m q h k B : ℕ} {T A : ℝ} {a : Bool} {σ : Bool → Bool}
variable {x y : S.label} {I J : Finset S.label} {e f : Edges F}
variable {V : ℕ → Motion χ} {E : Finset (S.label × S.label)}

theorem sparse (V : Motion χ) (pack : Spatial.Packing (R3 × ℝ) 201000000 B) (paths : LinearSlice.Paths m)
    (p : Rows S T U F (length V m (levels S.n))) :
    Sparse univ F q (price V B m (levels S.n)) := by
  let l := TravelBands.need V m (levels S.n)
  obtain ⟨A,sep,ok⟩ := p.rows
  obtain ⟨σ,v⟩ := signs p.thin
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
  obtain ⟨g,side⟩ := roles (S:=S) (F:=G) diff (fun _ _ g => ⟨g.1.1,g.1.2.1,trivial⟩)
  have h₀ : SetUp S k G i (fun t e => S.d (i t e)) := by
    refine ⟨side,h,fun _ _ => S.positive_d _ (h _ _).mem,?_,?_⟩
    · exact fun t e b c => Aspect.span (h t e).mem ((h t e).mem_of (on_edge e c))
        ((h t e).mem_of (on_edge e b))
    intro t l lt e f b hit
    have d := v (sep (r.strictMono lt) _ (u _ e) _ (u _ f)).1 _
      ((h _ _).mem_of (on_edge e b)) ((h _ _).mem_of hit)
    have eq : σ (i t e) (label e b) = k b := by cases b <;> [exact a t e; exact z t e]
    rw [eq] at d
    exact d
  exact TravelBands.travel V pack paths p.thin p.cap g h₀
    (fun _ _ e _ _ => (sep (r.strictMono e) _ (u _ _) _ (u _ _)).1)
    (fun _ _ e _ _ => (sep (r.strictMono e) _ (u _ _) _ (u _ _)).2) (Nat.le_succ l)

end
end Voronoi.TravelTest
