import Voronoi.Pace.Fixed

/-!
# Compressing an edge coloring one logarithm at a time

`Pace.count` uses `11*r+1` in the walk hypothesis.
The number of tested edges and the number of layers are exponential
in r. The proof of a single step ends at `Dash.nine`.
-/
