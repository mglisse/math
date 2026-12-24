import Voronoi.Arena.Stat

/-!
# Testing the original marked balls
-/

namespace Voronoi.Arena

open Finset Exponent Exponent.Nearest Departure
open scoped Classical
noncomputable section

variable {f : Frame R3} {A B t r s δ K M α θ : ℝ} {O X Y N P Q : R3}
variable {ι : Type} {L L' : ι → Site R3} {a b c d i j : ι}
variable {I V : Finset ι} {u v w : Site R3}
variable {n m k h : ℕ} {l z : Fin n → ℝ} {e : Fin m ↪o Fin n} {p q : Fin n}

variable {χ : Option ℕ} {S : Sample R3 χ} {a b c d : S.label}
variable {V W : Finset S.label} {Ω : Finset R3}
variable {F : Fin n → S.label → ℝ}

def origins (S : Sample R3 χ) := S.M.biUnion fun i => univ.image (S.Q i)

theorem origin (m : W ∈ S.M) (x : S.label) : S.Q W x ∈ origins S :=
  mem_biUnion.mpr ⟨W,m,mem_image_of_mem _ (mem_univ _)⟩

theorem seen (u : S.Hit W a b) (y : Aim f A B (ContactOrder.normal S W a) α)
    (x : dist (S.Q W a) O ≤ accuracy*(S.r W*α))
    (v : dist (S.Q W b) O ≤ accuracy*(S.r W*α))
    (w : dist ((S.L c).foot O) O ≤ accuracy*(S.r W*α)) :
    Seen S f A B O a b c :=
  ⟨W,u,y.view (S.positive_r _ u.mem) (ContactOrder.residual u.mem a).symm x
    ((closest _ _ (S.X W)).trans x) ((closest _ _ (S.X W)).trans v) w⟩

theorem test (x : Advice S f l z (origins S) F) (y : |s| = 1)
    (t : count χ ≤ n) (o : O ∈ origins S)
    (ac : a ≠ c) (bd : b ≠ d) (ca : S.color a = S.color c)
    (db : S.color b = S.color d) (cb : S.color c ≠ S.color b)
    (cap : ∀ k, ∀ i ∈ ({a,b,c,d} : Finset S.label), Framed f (l k) (S.L i))
    (order : ∀ k, signed s F k a ≤ signed s F k c ∧
      signed s F k c ≤ signed s F k b ∧ signed s F k b ≤ signed s F k d)
    (left : ∀ k, Seen S f (l k) (z k) O a b c) (right : ∀ k, Seen S f (l k) (z k) O c d b) :
    False :=
  x.exclude y t o (a:=a) (b:=b) (c:=c) (d:=d) ⟨ac,bd,ca,db,cb,cap,order,left,right⟩

end
end Voronoi.Arena
