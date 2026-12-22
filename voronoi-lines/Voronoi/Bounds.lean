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
import Voronoi.ContactOrder
import Voronoi.Guards
import Voronoi.Bundles
import Voronoi.Chords
import Voronoi.Pins
import Voronoi.Ribbons
import Voronoi.Breadth
import Voronoi.Aspect
import Voronoi.Scales
import Voronoi.Paths
import Voronoi.Travel
import Voronoi.FixedWidth
import Voronoi.Plateaus
import Voronoi.Windows
import Voronoi.Falling
import Voronoi.Stations
import Voronoi.Local
import Voronoi.Precision
import Voronoi.Forks
import Voronoi.Forks.Short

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
`Voronoi.ContactOrder` uses two local orders per pair on one range of radii.
`Voronoi.Guards` removes a logarithm with one transverse pair in each marked set.
`Voronoi.Bundles` works across arbitrarily small angles at relative separation.
`Voronoi.Chords` needs only separated projections, at arbitrary angles and radii.
`Voronoi.Pins` allows short chords with comparable angles and thin transverse spread.
`Voronoi.Ribbons` allows one exceptional transverse scale per pair.
`Voronoi.Breadth` uses one contact far from a winning line at arbitrary angles.
`Voronoi.Aspect` is uniform in the ratio of transverse width to diameter.
`Voronoi.Scales` allows this ratio to vary according to a common scale law.
`Voronoi.Paths` only needs growth of the width and the squared diameter divided by it.
`Voronoi.Travel` uses one threshold above the diameters and below the pressure scales.
`Voronoi.FixedWidth` treats one range of transverse widths at arbitrary diameters.
`Voronoi.Plateaus` permits bounded decreases of width as pressure grows.
`Voronoi.Windows` permits bounded decreases of both width and pressure.
`Voronoi.Falling` permits arbitrarily fast decreases of width with diameter.
`Voronoi.Stations` only needs bounded decreases of pressure with diameter.
`Voronoi.Local` uses the pressure comparison only for nearby marks.
`Voronoi.Precision` bounds all three counts using the separation of distinct directions.
`Voronoi.Forks` reduces the remaining logarithm to the height of a binary tree.
-/
