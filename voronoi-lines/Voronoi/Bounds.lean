import Voronoi.Rate
import Voronoi.Log
import Voronoi.Levels
import Voronoi.Sharp
import Voronoi.Width
import Voronoi.Transverse

/-!
# Verified upper bounds for nearest-line diagrams

`Voronoi.Lines` proves the exponent theorem. `Voronoi.Log` and
`Voronoi.Sharp` give successively smaller logarithmic factors.
`Voronoi.Levels` transfers the feature bound without logarithmic loss.
`Voronoi.Width` bounds exact sets in bands of contact diameter.
`Voronoi.Transverse` treats separated directions and contacts at all scales.
-/
