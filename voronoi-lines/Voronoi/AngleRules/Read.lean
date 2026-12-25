import Voronoi.AngleRules.Sign

/-!
# Extracting the five rules from one successful angular test
-/

namespace Voronoi.AngleRules

open Finset Exponent Exponent.Count Exponent.Nearest Angular AngularScale OffsetRules
open scoped Classical
noncomputable section

variable {E α : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {a b c d i j h l y z x : α} {F G : α → α → Prop}
variable {W : Finset (α × α)} {L : α → Site E} {f : Frame E}
variable {ε K θ : ℝ} {H X w : α → α → ℝ}

def Trial.rules (s : Trial W F f L ε K θ H X) : Rules (offset L) W where
  o := statistic f L θ
  H x b := ε*H x b*θ
  K := K
  big := s.basic.big
  pos _ _ u := (mul_pos (mul_pos s.basic.pos (s.center (s.sub u)).pos) s.pos).le
  rows _ _ _ _ p q ne eq := ne (s.inj (fst (s.sub p)) (fst (s.sub q)) eq)
  cols _ _ _ _ p q ne eq := ne (s.inj (snd (s.sub p)) (snd (s.sub q)) eq)
  orient _ _ p := s.orient (s.sub p)
  base _ _ p := s.lower (s.sub p)
  high _ _ p := (s.center (s.sub p)).off₂
  middle _ _ _ _ _ := fun p q => s.translate p q
  apart _ _ _ _ p q a b c x y := s.apart (s.sub p) (s.sub q) a b c
    (s.compare_iff.mp y) (s.compare_iff.mp x)
  jump _ _ _ := fun p q => s.unit_jump p q
  exclude _ _ _ _ _ _ := fun p => s.three p

end
end Voronoi.AngleRules
