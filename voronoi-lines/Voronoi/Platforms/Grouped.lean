import Voronoi.Platforms.Borrowers

/-!
# Partition into the two kinds of marks
-/

namespace Voronoi.Platforms

open Finset Exponent Exponent.Count Nearest Budget Orders Short
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {S : Sample R3 χ} {P : Angles χ} {V : ℕ → Motion χ}
variable {q k b m h n : ℕ} {J K γ ρ η δ R H c C A B M : ℝ}
variable {x y f g : ℕ → ℕ} {u v : ℕ → ℕ → ℕ}
variable {T U W : Sample R3 χ → Prop}
open Transverse
open Tier (Cost Rate)
attribute [local instance] Exposure.geometry
open Breadth Paths Stations
variable {ε : ℝ} {D : ℕ}

theorem grouped (pv : Current.Profile .height V) (pz : Tier.Rate .height 0 P.labels) (p₀ : Setup c ε η J)
    (low : 100*c ≤ (P.atQ 0).δ) : Guard.Bound (χ:=χ) (Grouped P c ε η J) (Tier.Rate .height 2) := by
  obtain ⟨n,f,l,h,test⟩ := angles P pz p₀.pos low
  let R := fun S : Sample R3 χ => ∃ z : Finset S.label → Bool, ∀ i ∈ S.M,
    Roots P c ε η J (S.piece z i) ∨ Borrowers c ε η J (S.piece z i)
  have both : Guard.Bound (χ:=χ) R (Tier.Rate .height 2) :=
    (roots pv pz p₀ (fun h => (test h).2) (l.add (.const 1)) h).split
      (borrowers pv p₀ (fun h => (test h).2) l h) (fun _ u => u)
  obtain ⟨C,u⟩ := Lending.partition
  refine both.partition C ?_
  rintro S ⟨a,t,g,δ,b,size⟩
  obtain ⟨r,β,k,cap,all⟩ := u S b
  refine ⟨β,k,cap,?_⟩
  intro j mj
  have q := all _ mj
  let I := (S.piece k j).M
  let z := fun i => decide (i = r i)
  refine ⟨z,?_⟩
  intro i _
  let U := ((S.piece k j).piece z i).M
  have sub : U ⊆ I := fun _ h => (mem_fiber.mp h).1
  have col (j) (u : j ∈ U) : z j = z i := (mem_fiber.mp u).2
  by_cases e : z i = true
  · exact .inl (q.roots sub (fun _ m => of_decide_eq_true ((col _ m).trans e)) low size)
  exact .inr (q.borrowers sub (fun _ m f => e ((col _ m).symm.trans (decide_eq_true f))))

end
end Voronoi.Platforms
