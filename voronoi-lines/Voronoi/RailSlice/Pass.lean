import Voronoi.RailSlice.Interpolate

/-!
# A single common scale orders the pairs
-/

namespace Voronoi.RailSlice

open Finset Exponent Exponent.Mixed CenterSlice TiltedLevel SideRails StripPaths
open scoped Classical
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {α β ι : Type} {A : α → Site E} {B : β → Site E}
variable {i k : α} {j l : β} {f : Frame E}
variable {X Y P Q U N O : E} {t u s h a b c H L : ℝ} {D : Site E}

theorem lane (pos : 0 < L) (path : JoinedIn (domain A B i j f O) X Y)
    (x : along f O ((A i).foot X) ≤ L/100) (y : along (turn f) O ((B j).foot X) ≤ L/100)
    (u : 4*L ≤ along f O ((A i).foot Y)) (v : 4*L ≤ along (turn f) O ((B j).foot Y)) :
    Nonempty (Lane A B i j f O L) := by
  obtain ⟨_,r,s⟩ := path.source_mem
  obtain ⟨p,h⟩ := path
  have a := r.small pos (by linarith only [pos,x])
  have b := s.small pos (by linarith only [pos,y])
  have g : ∀ t ∈ Set.Icc (0:ℝ) 1, p.extend t ∈ domain A B i j f O := by
    intro t m
    rw [p.extend_apply m]
    exact h _
  obtain ⟨τ,w,d⟩ := LiftedSlice.interpolate
    (delta_continuous (B j) f O L p.continuous_extend)
    (delta_continuous (A i) f O L p.continuous_extend)
    (by rw [delta,p.extend_zero]; exact sub_neg.mpr b)
    (by rw [delta,p.extend_zero]; exact sub_neg.mpr a)
    (by rw [delta,p.extend_one]; exact sub_pos.mpr (large (f:=turn f) pos v))
    (by rw [delta,p.extend_one]; exact sub_pos.mpr (large pos u))
  obtain ⟨U,V,⟨k,l,_⟩,⟨n,_,m⟩,e,z,q⟩ := join pos p.continuous_extend g d
  exact ⟨⟨⟨U,X,pos,k,l,r,x,e⟩,⟨V,X,pos,CenterSlice.flip n,m,s,y,z⟩,q⟩⟩

open Nearest

theorem order {χ : Option ℕ} {S : Sample E χ} {q : ℕ} (G : TestGraph S q)
    {U V : G.edge → E} (pos : 0 < L) (w : Free G.A G.B f O L)
    (p : ∀ e, JoinedIn (domain G.A G.B (G.l e) (G.m e) f O) (U e) (V e))
    (a : ∀ e, along f O ((G.A (G.l e)).foot (U e)) ≤ L/100)
    (b : ∀ e, along (turn f) O ((G.B (G.m e)).foot (U e)) ≤ L/100)
    (c : ∀ e, 4*L ≤ along f O ((G.A (G.l e)).foot (V e)))
    (d : ∀ e, 4*L ≤ along (turn f) O ((G.B (G.m e)).foot (V e))) :
    SixEdges.Blocks G :=
  blocks G w (fun e => lane pos (p e) (a e) (b e) (c e) (d e))

end
end Voronoi.RailSlice
