import Voronoi.Tandem.Centers

/-!
# One preliminary partition into separated groups
-/

namespace Voronoi.Tandem

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse Ribbon Tier
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {S : Sample R3 χ} {i j : Finset S.label}
variable {E F : Type} {T : R3 → E} {u : Finset S.label → E}
variable {w : Finset S.label → ℝ} {a b m n C L : ℕ} {R K J : ℝ} {f g x y : ℕ → ℕ}
variable {V : ℕ → Motion χ} {Q : Sample R3 χ → Prop}

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [MetricSpace F] [Nonempty F]

theorem Plan.groups (V : Motion χ) (p : Plan S T w F a b m R J f L)
    {B : ℕ} (pack : Spatial.Packing (E × ℝ) 4000 B) :
    ∃ (β : Type) (d : Finset S.label → β), (S.M.image d).card ≤ B*2+1 ∧ ∀ i ∈ S.M,
      Draw ((E × ℝ) × F) (b+1+steps V a) (max (gap R) J)
        (max (charge V a f (levels S.n)) L) m (S.piece d i) := by
  obtain ⟨u,h⟩ := S.choose_role 0
  let x := fun i => S.Q i (u i)
  obtain ⟨r,d,l,z⟩ := (spacing p.task.toGauge x).group pack
  refine ⟨ℕ,d,?_,?_⟩
  · have sub : S.M.image d ⊆ range (B*2+1) := by
      intro b hb
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hb
      exact mem_range.mpr (l i hi)
    convert (card_le_card sub).trans_eq (card_range _) using 1
    congr 2
    exact Subsingleton.elim _ _
  intro i _
  have sub : (S.piece d i).M ⊆ S.M := fun _ h => (mem_fiber.mp h).1
  exact centers V (p.sub sub) (z:=x) (u:=r)
    ⟨p.task.toGauge.sub sub,z.restrict i,fun j hj => ⟨_,(h j (sub hj)).1,rfl⟩⟩

end
end Voronoi.Tandem
