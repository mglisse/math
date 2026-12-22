import Voronoi.ContactOrder.Contacts
import Voronoi.Exponent.SideLeaf

/-!
# Keeping the original labels of the bounded subgraphs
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
variable {f v : Edge S} {c o j' : Bool} {g : Frame R3} {O N X Y T : R3} {ρ ξ ζ ω θ : ℝ}
variable {G : TestGraph S 0}

/-- The subgraph uses the original (unmarked) labels. Keep one
representative for every pair, with preference for f. -/
structure Retag (F : Finset (Edge S)) (f : Edge S) (o : Bool) (G : TestGraph S 0) where
  src : G.edge → Edge S
  mem : ∀ i, src i ∈ F
  left : ∀ i, site (src i) o = G.x i
  right : ∀ i, site (src i) (!o) = G.y i
  has : ∀ e ∈ F, G.Has (site e o) (site e (!o))
  base : G.edge
  first : src base = f

theorem retag (p : f ∈ F) (s : F ⊆ H) (size : F.card ≤ 6) (u : P.Valid H L)
    (v : roles H) (o : Bool) : ∃ G : TestGraph S 0, Nonempty (Retag F f o G) := by
  let W := fun x y => ∃ e ∈ F, site e o = x ∧ site e (!o) = y
  let tag := fun e : Edge S => (site e o,site e (!o))
  have r : RoleGraph S W (S.color (site f o)) (S.color (site f (!o))) := by
    refine ⟨((u.core _ (s p)).direct o).ne_color,?_⟩
    rintro x y ⟨e,m,rfl,rfl⟩
    exact ⟨v o _ (s m) _ (s p),v (!o) _ (s m) _ (s p)⟩
  have t (z) (l : z ∈ F.image tag) : W z.1 z.2 := by
    obtain ⟨e,m,rfl⟩ := mem_image.mp l
    exact ⟨e,m,rfl,rfl⟩
  obtain ⟨G,pick,seen⟩ := TestGraph.make (q:=0) r (F.image tag)
    ⟨_,mem_image_of_mem tag p⟩ (card_image_le.trans (by simpa using size)) t
  have has (e) (m : e ∈ F) := seen (tag e) (mem_image_of_mem tag m)
  obtain ⟨j,l,b⟩ := has f p
  have all (i : G.edge) : ∃ e ∈ F, site e o = G.x i ∧ site e (!o) = G.y i ∧ (i = j → e = f) := by
    by_cases q : i = j
    · subst i; exact ⟨f,p,l.symm,b.symm,fun _ => rfl⟩
    obtain ⟨e,h,c,d⟩ := pick i
    exact ⟨e,h,c,d,fun r => (q r).elim⟩
  choose src mem h using all
  exact ⟨G,⟨src,mem,fun i => (h i).1,fun i => (h i).2.1,has,j,(h j).2.2 rfl⟩⟩

theorem Retag.hit (r : Retag F f o G) {j : G.edge} (p : visits (r.src j) i) :
    S.Hit i (G.x j) (G.y j) := by
  rw [← r.left,← r.right]
  exact p.direct _

variable {χ : Option ℕ} {S : Sample R3 χ} {G : TestGraph S 0}

def translateGraph (G : TestGraph S 0) (O : R3) : TestGraph (relocate S O) 0 where
  I := G.I
  J := G.J
  edge := G.edge
  i := G.i
  j := G.j
  l := G.l
  m := G.m
  usedL := G.usedL
  usedR := G.usedR
  simple := G.simple
  capL := G.capL
  capR := G.capR
  roles := G.roles
  left := G.left
  right := G.right

theorem translate_foot (S : Sample R3 χ) (O X : R3) (x : S.label) :
    ((relocate S O).L x).foot (X-O) = (S.L x).foot X-O := by
  simpa only [Site.moved,inv_one,one_smul] using (S.L x).inUnits_foot O 1 X

theorem translate_win {j : G.edge} (p : Mixed.Win G.A G.B (G.l j) (G.m j) X) (O : R3) :
    Mixed.Win (translateGraph G O).A (translateGraph G O).B
      (G.l j) (G.m j) (X-O) := by
  have move (x y : S.label) :
      ((relocate S O).L x).score (X-O)-((relocate S O).L y).score (X-O) =
      (S.L x).score X-(S.L y).score X := by
    simpa only [Site.moved,inv_one,one_smul,one_pow,div_one] using
      (S.L x).inUnits_gap (S.L y) O 1 X
  constructor
  · exact sub_eq_zero.mp ((move (G.x j) (G.y j)).trans (sub_eq_zero.mpr p.tie))
  · intro l n
    exact sub_pos.mp (lt_of_lt_of_eq (sub_pos.mpr (p.left l n)) (move (G.x j) (G.i l)).symm)
  intro l n
  exact sub_pos.mp (lt_of_lt_of_eq (sub_pos.mpr (p.right l n)) (move (G.y j) (G.j l)).symm)

end
end Voronoi.ContactOrder
