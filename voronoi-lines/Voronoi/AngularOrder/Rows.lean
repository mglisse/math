import Voronoi.AngularOrder.Angles

/-!
# A row of applications of the angle and cylinder tests
-/

namespace Voronoi.AngularOrder

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

open Breadth Paths ShortPairs Tickets SpatialTree Voronoi.Plot Plot.Model Dial Rings
variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y z : S.label}
variable {N O Z X Y U : R3} {d r c θ τ ε δ σ A B C D E T K M R ρ κ η J L H : ℝ}
variable {n m h q F : ℕ} {P : Angles χ}
variable {I I₁ : Finset (Finset S.label)} {p : Plot.Parameters χ} {f : Model S p}
variable {e e' big : Bool} {b : Option Bool} {κ₁ : Type} {tag : Finset S.label → κ₁}
variable {E₀ : Finset (S.label × S.label)} {A₀ : Fin n → E₀ → Finset S.label}
variable {r₀ r₁ : Fin n} {a₀ a₁ : ↥E₀}
variable {G : Departure.Gauge}
open AngularTest
variable {u : Test p} {v : Finset S.label → R3} {g : Canopy.Net R3}
variable {w : g.Cell → ℕ} {D₁ D₂ : ℕ}
variable {B₀ : g.Cell}
variable {d₀ : Finset S.label → ℝ} {F₀ : Finset (S.label × S.label)}

def Task (u : Test p) (f : Model S p) (I : Finset (Finset S.label)) (big : Bool)
    (v : Finset S.label → R3) (b : Option Bool) :=
  b = none → big = true ∧ v = normalAt f ∧ (∀ i ∈ I, Bend.Big f i) ∧ Separated u f I

structure Rows (u : Test p) (f : Model S p) (I : Finset (Finset S.label)) (O : R3)
    (big : Bool) (v : Finset S.label → R3) (b : Option Bool)
    (k : Finset S.label) (d₀ : Finset S.label → ℝ)
    (Y : Fin n → E₀ → Finset S.label) : Prop where
  group : Place f I O
  core : k ∈ S.M
  task : Task u f I big v b
  mem : ∀ i x, Y i x ∈ I
  edge : ∀ i x, f.R.pair b (Y i x) = x.val
  outer : ∀ i x, Outer f big v (normalAt f k) (Y i x) (d₀ (Y i x))
  apart : ∀ i j, i < j → ∀ x y, spacing u*d₀ (Y i x) ≤ d₀ (Y j y)
  distant : ∀ e, b = some e → ∀ i x,
    Accurate u f big (normalAt f k) (Y i x) x.val.1 (d₀ (Y i x))

namespace Rows
variable (a : Rows u f I O big v b k d₀ A₀)
include a

theorem sub (j : F₀ ⊆ E₀) (c : Fin m ↪o Fin n) :
    Rows u f I O big v b k d₀ (E₀:=F₀) (fun i x => A₀ (c i) ⟨x.val,j x.prop⟩) :=
  ⟨a.group,a.core,a.task,fun _ _ => a.mem ..,fun _ _ => a.edge ..,fun _ _ => a.outer ..,
    fun _ _ h _ _ => a.apart _ _ (c.strictMono h) ..,fun e y _ _ => a.distant e y ..⟩

theorem ordinary (l : u.rows ≤ n)
    (c : ∀ i x, Accurate u f big (normalAt f k) (A₀ i x) x.val.1 (d₀ (A₀ i x))) :
    Timeline.Cheap E₀ (density (u.rate (levels S.n))) := by
  obtain ⟨H,z⟩ := room u a.group
  let r := Fin.castLEOrderEmb l
  apply AngularTest.graph u (O:=O) (H:=H) (N:=normalAt f k) (norm_normal a.core (role f a.core false))
    (fun i => A₀ (r i))
  · intro i x
    have d := f.roles.hit (a.group.mem (a.mem (r i) x)) b
    rw [a.edge] at d
    exact regular d z (a.mem _ _) a.core (c _ _).size
  intro i j h x y
  exact (c _ _).gap (c _ _) (a.apart _ _ (r.strictMono h) x y) (a.outer ..).pos

end Rows

end
end Voronoi.AngularOrder
