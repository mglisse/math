import Voronoi.ContactOrder.Panel

/-!
# One direction for all edges on a sublist
-/

namespace Voronoi.ContactOrder

open Finset Exponent Exponent.Count Nearest Budget
open scoped Classical
noncomputable section

variable {d₀ : ℕ}
variable {S : Sample R3 (some d₀)} {i j l : Finset S.label} {x y : S.label}
variable {b n k q L C h m : ℕ} {R K ε s t d r δ η : ℝ}
open Endpoint Timeline
variable {H F : Finset (Edge S)} {e w z : Edge S} {a : Bool} {P : ListData S b K} {k' : Fin b}
open Height
variable {B : Scale R3} {X Y N T : R3}

theorem words {α β : Type} [Fintype α] [Fintype β] {H : Finset (α × α)}
    (f : α × α → Fin b → β) (many : Fintype.card β*m < b)
    (pay : ∀ F ⊆ H, F.Nonempty → ∀ g : Fin (m+1) ↪o Fin b,
      (∀ e ∈ F, ∀ w ∈ F, ∀ i j, f e (g i) = f w (g j)) → Cheap F C) :
    Cheap H (C*(2*(Fintype.card β)^b)) := by
  refine finite_code f (by simp) ?_
  intro F s h same
  obtain ⟨e,he⟩ := h
  obtain ⟨t,g,x⟩ := repeated (f e) many
  refine pay F s ⟨_,he⟩ g ?_
  intro z m w n i j
  rw [same z m e he,same w n e he,x,x]

open Log
namespace Patch

theorem grouped (u : Patch P H L η B δ) (p : roles H)
    (test : Distant.FarTest R3 0 n (10000+1) (2000*δ)) (many : Middle.layers (Exposure.charge 0 n d₀) ≤ m+1)
    {c : R3 → Fin q} (size : ∀ x y, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → c x = c y → ‖x-y‖ < δ)
    (count : Fintype.card (Fin q)*m < b) :
    Cheap H (L*Orders.density (Display.cost (m+1))*(2*(Fintype.card (Fin q))^b)) := by
  refine words (fun e k => c (dir P B e k)) count ?_
  rintro F s ⟨e,h⟩ g t
  refine ((u.sub s).pick (Nat.succ_pos _) g).sparse h (p.sub s) ?_ test many
  intro w r k j
  exact (size _ _ (u.unit_dir (s r) (g k)).le (u.unit_dir (s h) (g j)).le (t _ r _ h k j)).le

end Patch

/-- Only chords in one factor-two band occur here. -/
def Banded (P : ListData S b K) (H : Finset (Edge S)) (d : ℝ) :=
  ∀ e ∈ H, P.D e ∈ Set.Icc (4*d) (8*d)

def single (P : ListData S b K) (H : Finset (Edge S)) :=
  ∃ d : ℝ, 0 < d ∧ Banded P H d

abbrev Full := Data × Data

def details (P : ListData S b K) (e : Edge S) : Full := (P.data e false,P.data e true)

theorem Far.local_data (u : Far P H L η) (p : Banded P H d) :
    incident H (details P) (40*d) := by
  intro a e m w n h
  have t := u.next_to m n h
  have l := u.within m
  have x := (p _ m).2
  have y := (p _ n).2
  rw [Prod.dist_eq]
  refine max_le ?_ ?_
  · change dist (P.data e false) (P.data w false) ≤ _
    linarith only [t,l,x,y,u.positive m]
  · change dist (P.data e true) (P.data w true) ≤ _
    linarith only [t,l,x,y,u.positive m,u.data_close m true,u.data_close n true,
      dist_triangle_left (P.data e true) (P.data w true) (P.data e false),
      dist_triangle (P.data e false) (P.data w false) (P.data w true)]

end
end Voronoi.ContactOrder
