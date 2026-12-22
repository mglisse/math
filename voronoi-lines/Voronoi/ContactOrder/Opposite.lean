import Voronoi.ContactOrder.Strict

/-!
# First test. Long continuations at both ends are impossible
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
open Local
namespace Scene
variable (u : Scene P H L η c f o g)
include u

theorem remote (m : e ∈ H) (q : side a f = side a e) (l : 1000*P.D f ≤ P.D e) :
    AtZero P g.N (P.Q f o) e a (P.D e/100) :=
  ((u.either a).shift u.toValid u.root m q).weaken
    (by linarith only [u.within u.root,l,u.positive u.root])

theorem facing_right {Z : Exposure.Layout S} (z : Tweak Z P f g η (1/100000))
    (tiny : 1000*η ≤ 1/100000)
    (win : Window g.N (P.Y f) (P.D f) (1/100000) X) :
    FarFoot g.N g.e ((Z.1 (site f (!o))).foot X-P.Q f o) (P.D f) := by
  have t := u.far_end z u.root_link
    (u.reference.weaken (by linarith only [u.positive u.root] : 0 ≤ P.D f/100)) tiny win
  simpa only [axisFrom,if_true] using t

theorem no_opposite (tiny : 1000*η ≤ 1/100000)
    (cuts : AnnularCuts R3 0 n) (many : n+1+Exposure.loss d₀ (Exposure.cap 0) ≤ b) (wide : 8 ≤ K)
    (m : w ∈ H) (l : side (!o) f = side (!o) w) (d : 1000*P.D f ≤ P.D w)
    (v : e ∈ H) (s : side o f = side o e) (r : 1000*P.D f ≤ P.D e) : False := by
  have p := u.positive u.root
  have t := Link.direct u.root p m l (by linarith only [d,p])
  have y := Link.direct u.root p v s (by linarith only [r,p])
  let B : Finset (Edge S) := {f,w,e}
  have links (x) (h : x ∈ B) : Link P H f x := by
    simp only [B,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl
    · exact u.root_link
    · exact t
    · exact y
  have cap : B.card ≤ 6 := by
    unfold B
    exact (card_insert_le _ _).trans ((Nat.add_le_add_right (card_insert_le _ _) _).trans
      (by simp))
  obtain ⟨G,⟨a⟩⟩ := retag (show f ∈ B by simp [B]) (fun x j => (links x j).mem) cap
    u.toValid u.colors o
  obtain ⟨Z,z,good⟩ := Exposure.realize (u.tweak (by norm_num : (0:ℝ) < 1/100000))
  obtain ⟨Q,win,room,across⟩ := u.choose_slice a links cuts many wide z good
  obtain ⟨i,hi,ki⟩ := a.has w (by simp [B])
  obtain ⟨j,hj,kj⟩ := a.has e (by simp [B])
  have small := u.small_end z tiny (room j)
  have old := u.facing_right z tiny (room i)
  have left := u.far_end z t (u.remote m l d) tiny (room i)
  have right := u.far_end z y (u.remote v s r) tiny (room j)
  rw [axisFrom,if_neg (by cases o <;> decide),Bool.not_not] at left
  rw [axisFrom,if_pos rfl] at right
  have li : G.y i = site f (!o) := ki.trans (congrArg Prod.fst l.symm)
  have lj : G.x j = site f o := hj.trans (congrArg Prod.fst s.symm)
  apply Barrier.conflict (G:=good.move G) (i:=i) (j:=j) (O:=P.Q f o) p d r (win i) (win j) (across i j)
  · change ‖(Z.1 (G.x j)).foot (Q j)-_‖ ≤ _
    rw [lj]; exact small.1
  · change |Height.z _ ((Z.1 (G.x j)).foot (Q j)-_)| ≤ _
    rw [lj]; exact small.2
  · change FarFoot _ _ ((Z.1 (G.y i)).foot (Q i)-_) _
    rw [li]; exact old
  · change FarFoot _ _ ((Z.1 (G.x i)).foot (Q i)-_) _
    rw [hi]; exact left
  · change FarFoot _ _ ((Z.1 (G.y j)).foot (Q j)-_) _
    rw [kj]; exact right

end Scene

end
end Voronoi.ContactOrder
