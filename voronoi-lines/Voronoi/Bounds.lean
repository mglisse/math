import Voronoi.Rate
import Voronoi.Log
import Voronoi.Levels
import Voronoi.Sharp
import Voronoi.Width
import Voronoi.Transverse
import Voronoi.Nearby
import Voronoi.Germ
import Voronoi.Uniform
import Voronoi.Repetition
import Voronoi.Repetition.Special
import Voronoi.Anchors

/-!
# Verified upper bounds for nearest-line diagrams

`Voronoi.Lines` proves the exponent theorem. `Voronoi.Log` and
`Voronoi.Sharp` give successively smaller logarithmic factors.
`Voronoi.Levels` transfers the feature bound without logarithmic loss.
`Voronoi.Width` bounds exact sets in bands of contact diameter.
`Voronoi.Transverse` assumes one transverse pair and separated contacts.
`Voronoi.Nearby` allows arbitrarily close contacts with one transverse pair.
`Voronoi.Fan` counts the multiplicities away from large continuing groups.
`Voronoi.Germ` transfers incidence bounds using tested quartets from those groups.
`Voronoi.Exposure` bounds the total with the same logarithmic exponent as features.
`Voronoi.Uniform` gives a bound for the total using absolute constants.
`Voronoi.Repetition` reduces the remaining factor to a power of the double log.
`Voronoi.Anchors` saves a whole logarithm by using the actual center directions.
-/
